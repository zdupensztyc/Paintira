# Author: Ździsław Dupensztyc
import tkinter as tk
from tkinter import ttk, colorchooser, filedialog, messagebox, simpledialog
from PIL import (
    Image, ImageDraw, ImageTk, ImageOps, ImageColor,
    ImageFilter, ImageEnhance, ImageChops, ImageFont
)
import colorsys
import os
import math
import inspect
import random
from functools import lru_cache
from types import SimpleNamespace
BG = "#1a1a20"; WORK = "#202028"; PANEL = "#252530"
BAR = "#26262f"; HEADER = "#2c2c38"; ACCENT = "#7aa2f7"
ACCENT_DARK = "#5c8ae6"; TEXT = "#e6e6ef"; TEXT_DIM = "#8f8fa3"
BORDER = "#101018"; HOVER = "#32323f"; PRESSED = "#3b5b9e"

WHEEL_SIZE = 168
WHEEL_CENTER = (WHEEL_SIZE - 1) / 2
WHEEL_RADIUS = WHEEL_SIZE / 2 - 2

_R = getattr(Image, "Resampling", Image)
RESAMPLE_NEAR = _R.NEAREST
RESAMPLE_LANCZOS = _R.LANCZOS
RESAMPLE_BOX = _R.BOX
RESAMPLE_BILINEAR = _R.BILINEAR
TRANS = getattr(Image, "Transpose", Image)

SHIFT_MASK = 0x0001
CTRL_MASK = 0x0004
ALT_MASK = 0x0008 | 0x20000

CHECKER_TILE = 8
CHECKER_PERIOD = CHECKER_TILE * 2
MAX_STAMPS_PER_EVENT = 2048
OVERLAY_CHOP = getattr(ImageChops, "overlay", None)

BLEND_MODES = ["Normal", "Multiply", "Screen", "Overlay",
               "Lighten", "Darken", "Difference"]

STAMP_TOOLS = ("Brush", "Pencil", "Eraser", "Clone Stamp",
               "Smudge", "Dodge", "Burn", "Blur")
SHAPE_TOOLS = ("Line", "Rectangle", "Ellipse")

TOOL_HOTKEYS = {
    "v": "Move", "b": "Brush", "e": "Eraser", "p": "Pencil",
    "l": "Line", "r": "Rectangle", "o": "Ellipse", "t": "Text",
    "g": "Gradient", "c": "Clone Stamp", "i": "Eyedropper",
    "z": "Zoom", "h": "Pan", "m": "Rectangle Select",
    "u": "Magic Wand", "y": "Lasso",
}

def union_boxes(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return (min(a[0], b[0]), min(a[1], b[1]),
            max(a[2], b[2]), max(a[3], b[3]))

class ScrollableFrame(tk.Frame):
    def __init__(self, parent, bg=PANEL):
        super().__init__(parent, bg=bg)
        self.canvas = tk.Canvas(self, bg=bg, highlightthickness=0)
        self.scrollbar = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
        self.inner = tk.Frame(self.canvas, bg=bg)
        self.inner.bind("<Configure>",
                        lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.canvas.configure(yscrollcommand=self.scrollbar.set)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.scrollbar.pack(side="right", fill="y")
        self.canvas.bind("<MouseWheel>", self._on_mousewheel)
        self.canvas.bind("<Button-4>", self._on_mousewheel)
        self.canvas.bind("<Button-5>", self._on_mousewheel)

    def bind_widget(self, widget):
        def _bind(w):
            w.bind("<MouseWheel>", self._on_mousewheel)
            w.bind("<Button-4>", self._on_mousewheel)
            w.bind("<Button-5>", self._on_mousewheel)
            for child in w.winfo_children():
                _bind(child)
        _bind(widget)

    def bind_children(self):
        self.bind_widget(self.inner)

    def _on_mousewheel(self, event):
        if hasattr(event, "delta") and event.delta:
            amount = int(-1 * (event.delta / 120))
        else:
            amount = -1 if event.num == 4 else 1
        self.canvas.yview_scroll(amount, "units")

@lru_cache(maxsize=4)
def make_color_wheel_image(size=WHEEL_SIZE):
    image = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    pixels = image.load()
    center = (size - 1) / 2
    radius = size / 2 - 2
    for y in range(size):
        for x in range(size):
            dx, dy = x - center, y - center
            distance = math.hypot(dx, dy)
            if distance <= radius:
                hue = (math.atan2(-dy, dx) / math.tau) % 1.0
                saturation = min(1.0, distance / radius)
                r, g, b = colorsys.hsv_to_rgb(hue, saturation, 1.0)
                pixels[x, y] = (int(r * 255), int(g * 255), int(b * 255), 255)
    return image

class Paintira:
    def __init__(self, root):
        self.root = root
        self.root.title("Paintira 0.5v")
        self.root.geometry("1600x1000")
        self.root.minsize(1200, 800)
        self.root.configure(bg=BG)

        self.workspace_width = 1000
        self.workspace_height = 700
        self.zoom = 1.0
        self.file_path = None

        self.current_color = "#202020"
        self.secondary_color = "#FFFFFF"
        self.bg_color_var = tk.StringVar(value="#FFFFFF")
        self.stroke_button = 1

        self.current_tool = "Brush"
        self.tool_before_picker = "Brush"
        self.brush_size = 8
        self.clipboard = None

        self.layers = []
        self.active_layer = 0
        self.layer_rows = {}

        self.undo_stack = []
        self.redo_stack = []
        self.history_labels = ["New Image"]
        self.redo_labels = []
        self.max_history = 20

        self.start_x = None
        self.start_y = None
        self.last_x = None
        self.last_y = None
        self.snapshot = None
        self.snapshot_layer = 0
        self.preview_id = None
        self._stroke_ctx = None
        self._fast_line = False
        self.smooth_x = None
        self.smooth_y = None

        self._pending_stroke = None
        self._stroke_timer = None
        self._alpha_mask_cache = {}

        self.move_start = None
        self.move_last = None
        self.move_kind = None
        self.move_before = None
        self.move_layer_base = None
        self.move_mask_base = None
        self.move_box_base = None
        self.move_bbox = None
        self.move_moved = False

        self.selection_mask = None
        self.selection_box = None
        self.selection_points = None
        self.selection_shape = None
        self.selection_in_progress = False
        self.select_start = None
        self.last_mouse_image = (0, 0)

        self.clone_source = None
        self.clone_sample = None
        self.clone_offset = (0, 0)

        self.image_item = None
        self.tk_image = None
        self.display_rgb = None
        self.display_size = (1, 1)
        self.wheel_photo = None
        self.tooltip_window = None
        self.layer_thumbnails = []
        self.thumb_cache = {}
        self.composite_cache = {}
        self.checker_phase_cache = {}
        self.brush_cache = {}

        self._photo_paste_obj = None
        self._photo_paste_mode = None
        self._photo_paste_kw = None

        self._pending_dirty = None
        self._pending_timer = None
        self._motion_timer = None
        self._last_motion = None

        self.cursor_items = []
        self.cursor_id = False

        self._zoom_busy = False
        self._opacity_busy = False
        self._opacity_before = None
        self.max_display_pixels = 8_000_000
        self.display_tile_size = 384

        self.recent_colors = []
        self.recent_swatches = []
        self._collapsed = set()
        self._section_bodies = {}
        self.brush_preview = None
        self.info_text_var = tk.StringVar(value="")

        self.width_var = tk.StringVar(value=str(self.workspace_width))
        self.height_var = tk.StringVar(value=str(self.workspace_height))
        self.hex_var = tk.StringVar(value=self.current_color)
        self.zoom_var = tk.StringVar(value="100%")
        self.size_var = tk.StringVar(value=str(self.brush_size))
        self.opacity_var = tk.IntVar(value=100)
        self.opacity_label_var = tk.StringVar(value="100%")
        self.hardness_var = tk.IntVar(value=100)
        self.hardness_label_var = tk.StringVar(value="100%")
        self.spacing_var = tk.IntVar(value=15)
        self.tolerance_var = tk.IntVar(value=15)
        self.fill_var = tk.StringVar(value="Outline")
        self.blend_var = tk.StringVar(value="Normal")
        self.font_size_var = tk.IntVar(value=12)
        self.alpha_var = tk.IntVar(value=255)
        self.r_var = tk.StringVar(value="32")
        self.g_var = tk.StringVar(value="32")
        self.b_var = tk.StringVar(value="32")
        self.strength_var = tk.IntVar(value=50)
        self.strength_label_var = tk.StringVar(value="50%")
        self.gradient_type_var = tk.StringVar(value="Linear")
        self.show_grid_var = tk.BooleanVar(value=False)
        self.grid_size_var = tk.StringVar(value="32")

        self.fast_render_var = tk.BooleanVar(value=True)
        self.smooth_upscale_var = tk.BooleanVar(value=False)
        self.show_checker_var = tk.BooleanVar(value=True)
        self.show_cursor_var = tk.BooleanVar(value=True)
        self.max_mp_var = tk.IntVar(value=8)
        self.history_limit_var = tk.IntVar(value=20)
        self.frame_delay_var = tk.IntVar(value=8)
        self.perf_info_var = tk.StringVar(value="")

        self.brush_shape_var = tk.StringVar(value="Round")
        self.smooth_var = tk.IntVar(value=0)
        self.smooth_label_var = tk.StringVar(value="0%")
        self.symmetry_var = tk.StringVar(value="None")

        self.feather_var = tk.IntVar(value=0)
        self.antialias_var = tk.BooleanVar(value=True)
        self.copy_merged_var = tk.BooleanVar(value=False)
        self.paste_at_cursor_var = tk.BooleanVar(value=False)
        self.paste_new_layer_var = tk.BooleanVar(value=False)

        self.layer_opacity_var = tk.IntVar(value=100)
        self.layer_opacity_label_var = tk.StringVar(value="100%")
        self.layer_mode_var = tk.StringVar(value="Normal")

        self.blur_radius_var = tk.IntVar(value=2)
        self.posterize_bits_var = tk.IntVar(value=4)
        self.solarize_var = tk.IntVar(value=128)
        self.hue_var = tk.IntVar(value=0)
        self.temp_var = tk.IntVar(value=0)
        self.vignette_var = tk.IntVar(value=45)
        self.noise_var = tk.IntVar(value=10)
        self.threshold_var = tk.IntVar(value=128)
        self.level_black_var = tk.IntVar(value=0)
        self.level_white_var = tk.IntVar(value=255)
        self.workflow_type_var = tk.StringVar(value="Blur")
        self.duotone_hi_var = tk.StringVar(value="#FFFFFF")
        self.duotone_lo_var = tk.StringVar(value="#000000")

        self.opacity_var.trace_add("write", lambda *a: self.opacity_label_var.set(f"{self.opacity_var.get()}%"))
        self.hardness_var.trace_add("write", lambda *a: self.hardness_label_var.set(f"{self.hardness_var.get()}%"))
        self.smooth_var.trace_add("write", lambda *a: self.smooth_label_var.set(f"{self.smooth_var.get()}%"))
        self.layer_opacity_var.trace_add("write", lambda *a: self.layer_opacity_label_var.set(f"{self.layer_opacity_var.get()}%"))
        self.strength_var.trace_add("write", lambda *a: self.strength_label_var.set(f"{self.strength_var.get()}%"))
        self.size_var.trace_add("write", lambda *a: self.update_brush_from_var())
        self.size_var.trace_add("write", lambda *a: self.update_brush_preview())
        self.hardness_var.trace_add("write", lambda *a: self.update_brush_preview())
        self.brush_shape_var.trace_add("write", lambda *a: self.update_brush_preview())

        self.push_recent(self.current_color)
        self.push_recent(self.secondary_color)

        self.layers.append(self.make_layer("Background", opaque=True))
        self.layers.append(self.make_layer("Layer 1"))
        self.active_layer = 1

        self.setup_style()
        self.setup_ui()
        self.refresh_layers()
        self.refresh_history()
        self.rebuild_display()
        self.select_tool("Brush")
        self.update_status()
        self.setup_drag_and_drop()
        self.bind_shortcuts()

    def layer_dict(self, name, image, visible=True, opacity=255, mode="Normal"):
        return {"name": name, "image": image, "visible": visible,
                "opacity": max(0, min(255, int(opacity))),
                "mode": mode if mode in BLEND_MODES else "Normal"}

    def make_layer(self, name, opaque=False):
        if opaque:
            try:
                fill = ImageColor.getcolor(self.bg_color_var.get(), "RGBA")
            except Exception:
                fill = (255, 255, 255, 255)
        else:
            fill = (0, 0, 0, 0)
        return self.layer_dict(
            name,
            Image.new("RGBA", (self.workspace_width, self.workspace_height), fill),
            True, 255
        )

    def cow_all(self):
        for layer in self.layers:
            layer["image"] = layer["image"].copy()

    def setup_style(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure(".", background=PANEL, foreground=TEXT, font=("Segoe UI", 9))
        style.configure("TFrame", background=PANEL)
        style.configure("TLabel", background=PANEL, foreground=TEXT)
        style.configure("TButton", background="#33333f", foreground=TEXT,
                        padding=(9, 5), borderwidth=0, focuscolor=PANEL)
        style.map("TButton",
                  background=[("!disabled", "#33333f"),
                              ("active", ACCENT),
                              ("pressed", ACCENT_DARK)],
                  foreground=[("!disabled", TEXT), ("active", "#ffffff"),
                              ("pressed", "#ffffff")])
        style.configure("TEntry", fieldbackground=HEADER, foreground="#ffffff",
                        insertcolor="#ffffff", padding=4)
        style.configure("TSpinbox", fieldbackground=HEADER, foreground="#ffffff",
                        arrowcolor=TEXT, padding=2)
        style.configure("TCombobox", fieldbackground=HEADER, foreground="#ffffff",
                        arrowcolor=TEXT)
        style.configure("TScrollbar", background="#3a3a48", troughcolor=HEADER,
                        bordercolor=HEADER, arrowcolor=TEXT)
        style.configure("TScale", background=PANEL, troughcolor=HEADER)
        style.configure("TCheckbutton", background=PANEL, foreground=TEXT, focuscolor=PANEL)
        style.map("TCheckbutton", background=[("active", PANEL)])
        style.configure("TNotebook", background=HEADER, borderwidth=0)
        style.configure("TNotebook.Tab", background="#292934", foreground=TEXT_DIM,
                        padding=(16, 6), borderwidth=0)
        style.map("TNotebook.Tab",
                  background=[("selected", PANEL)],
                  foreground=[("selected", "#ffffff")])

    def flat_button(self, parent, text, command=None, width=None, tip=None):
        b = tk.Button(
            parent, text=text, command=command,
            bg=PANEL, fg=TEXT, activebackground=ACCENT, activeforeground="#ffffff",
            relief="flat", borderwidth=0, font=("Segoe UI", 9),
            padx=10, pady=4, cursor="hand2"
        )
        if width is not None:
            b.configure(width=width)

        def on_enter(e):
            if b["bg"] in (PANEL, HOVER):
                b.configure(bg=HOVER)
        def on_leave(e):
            if b["bg"] == HOVER:
                b.configure(bg=PANEL)
        b.bind("<Enter>", on_enter)
        b.bind("<Leave>", on_leave)
        if tip:
            self.create_tooltip(b, tip)
        return b

    def make_section(self, parent, text):
        hdr = tk.Frame(parent, bg=HEADER, height=30)
        hdr.pack(fill="x")
        hdr.pack_propagate(False)
        tk.Frame(hdr, bg=ACCENT, width=3).pack(side="left", fill="y")
        arrow = tk.Label(hdr, text="▾", bg=HEADER, fg=TEXT_DIM,
                         font=("Segoe UI", 8, "bold"))
        arrow.pack(side="right", padx=(0, 10))
        lbl = tk.Label(hdr, text=text, bg=HEADER, fg="#ffffff",
                       font=("Segoe UI", 9, "bold"))
        lbl.pack(side="left", padx=(10, 4))
        body = tk.Frame(parent, bg=PANEL)
        body.pack(fill="x")
        key = text

        def toggle(e=None):
            if key in self._collapsed:
                self._collapsed.discard(key)
                body.pack(fill="x")
                arrow.configure(text="▾")
            else:
                self._collapsed.add(key)
                body.pack_forget()
                arrow.configure(text="▸")
        for w in (hdr, lbl, arrow):
            w.bind("<Button-1>", toggle)
        self._section_bodies[key] = body
        return body

    def create_tooltip(self, widget, text):
        def on_enter(event):
            if self.tooltip_window:
                self.tooltip_window.destroy()
                self.tooltip_window = None
            x = widget.winfo_rootx() + 24
            y = widget.winfo_rooty() + widget.winfo_height() + 5
            tw = tk.Toplevel(widget)
            tw.wm_overrideredirect(True)
            tw.wm_geometry(f"+{x}+{y}")
            tk.Label(tw, text=text, background="#ffffe0", relief="solid",
                     borderwidth=1, font=("Segoe UI", 9), fg="#000000").pack()
            self.tooltip_window = tw

        def on_leave(event):
            if self.tooltip_window:
                self.tooltip_window.destroy()
                self.tooltip_window = None

        widget.bind("<Enter>", on_enter)
        widget.bind("<Leave>", on_leave)

    def make_check(self, parent, text, var, command=None):
        return tk.Checkbutton(
            parent, text=text, variable=var, command=command,
            bg=PANEL, fg=TEXT, activebackground=PANEL, activeforeground=TEXT,
            selectcolor=HEADER, highlightthickness=0, bd=0,
            font=("Segoe UI", 9), anchor="w"
        )

    def add_spin_row(self, parent, label, var, lo, hi, width=6, apply_label=None, command=None):
        row = tk.Frame(parent, bg=PANEL)
        row.pack(fill="x", padx=8, pady=3)
        tk.Label(row, text=label, bg=PANEL, fg=TEXT, width=13, anchor="w").pack(side="left")
        cmd = command or (lambda: None)
        spin = ttk.Spinbox(row, from_=lo, to=hi, textvariable=var, width=width,
                           command=cmd)
        spin.pack(side="left", padx=3)
        spin.bind("<Return>", lambda e: cmd())
        tk.Label(row, textvariable=var, bg=PANEL, fg=TEXT_DIM, width=5).pack(side="left")
        if apply_label:
            ttk.Button(row, text=apply_label, width=7, command=cmd).pack(side="left", padx=3)
        return row

    def add_scale_row(self, parent, label, var, lo, hi,
                      apply_label=None, command=None, length=110):
        row = tk.Frame(parent, bg=PANEL)
        row.pack(fill="x", padx=8, pady=3)
        tk.Label(row, text=label, bg=PANEL, fg=TEXT, width=13, anchor="w").pack(side="left")
        cb = (lambda v, c=command: c()) if command else None
        tk.Scale(row, from_=lo, to=hi, orient="horizontal", variable=var,
                 bg=PANEL, fg=TEXT, troughcolor=HEADER, highlightthickness=0,
                 length=length, showvalue=False, command=cb).pack(side="left", padx=3)
        tk.Label(row, textvariable=var, bg=PANEL, fg=TEXT_DIM, width=5).pack(side="left")
        if apply_label:
            ttk.Button(row, text=apply_label, width=7, command=command).pack(side="left", padx=3)
        return row

    def create_menu(self):
        menubar = tk.Menu(self.root, bg=PANEL, fg=TEXT,
                          activebackground=ACCENT, activeforeground="white")
        self.root.config(menu=menubar)

        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="File", menu=m)
        m.add_command(label="New Image...", command=self.new_image_dialog)
        m.add_command(label="New 1000 x 700", command=self.clear_all_layers)
        m.add_command(label="Open... (Ctrl+O)", command=self.open_image)
        m.add_command(label="Save (Ctrl+S)", command=self.quick_save)
        m.add_command(label="Save As... (Ctrl+Shift+S)", command=self.save_image)
        m.add_separator()
        m.add_command(label="Export PNG", command=lambda: self.save_image_to_path(
            filedialog.asksaveasfilename(defaultextension=".png",
                                         filetypes=[("PNG", "*.png")])))
        m.add_command(label="Export JPG", command=lambda: self.save_image_to_path(
            filedialog.asksaveasfilename(defaultextension=".jpg",
                                         filetypes=[("JPEG", "*.jpg *.jpeg")])))
        m.add_command(label="Export BMP", command=lambda: self.save_image_to_path(
            filedialog.asksaveasfilename(defaultextension=".bmp",
                                         filetypes=[("BMP", "*.bmp")])))
        m.add_command(label="Export GIF", command=lambda: self.save_image_to_path(
            filedialog.asksaveasfilename(defaultextension=".gif",
                                         filetypes=[("GIF", "*.gif")])))
        m.add_separator()
        m.add_command(label="Image Info (Ctrl+I)", command=self.show_image_info)
        m.add_separator()
        m.add_command(label="Exit", command=self.root.quit)

        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="Edit", menu=m)
        m.add_command(label="Undo (Ctrl+Z)", command=self.undo)
        m.add_command(label="Redo (Ctrl+Y)", command=self.redo)
        m.add_separator()
        m.add_command(label="Cut (Ctrl+X)", command=self.cut_selection)
        m.add_command(label="Copy (Ctrl+C)", command=self.copy_selection)
        m.add_command(label="Copy Merged (Ctrl+Shift+C)", command=self.copy_merged_shortcut)
        m.add_command(label="Paste (Ctrl+V)", command=self.paste_selection)
        m.add_command(label="Paste at Cursor (Ctrl+Shift+V)", command=self.paste_at_cursor_shortcut)
        m.add_separator()
        m.add_command(label="Select All (Ctrl+A)", command=self.select_all)
        m.add_command(label="Deselect (Ctrl+D)", command=self.clear_selection)
        m.add_command(label="Clear Selection (Delete)", command=self.delete_selection)
        m.add_command(label="Clear Layer", command=self.clear_active_layer)
        m.add_separator()
        m.add_command(label="Move Layer Left 1px", command=lambda: self.nudge_move_direct(-1, 0))
        m.add_command(label="Move Layer Right 1px", command=lambda: self.nudge_move_direct(1, 0))
        m.add_command(label="Move Layer Up 1px", command=lambda: self.nudge_move_direct(0, -1))
        m.add_command(label="Move Layer Down 1px", command=lambda: self.nudge_move_direct(0, 1))
        m.add_separator()
        for label, kind in [("Expand Selection", "Expand"), ("Shrink Selection", "Shrink"),
                            ("Invert Selection", "Invert"), ("Feather Selection", "Feather")]:
            m.add_command(label=label, command=lambda k=kind: self.modify_selection(k))

        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="View", menu=m)
        m.add_command(label="Fit to Window (Ctrl+0)", command=self.fit_workspace)
        m.add_command(label="100% (Ctrl+1)", command=lambda: self.set_zoom(1.0))
        m.add_command(label="200% (Ctrl+2)", command=lambda: self.set_zoom(2.0))
        m.add_command(label="Zoom In (Ctrl++)", command=lambda: self.set_zoom(self.zoom * 1.2))
        m.add_command(label="Zoom Out (Ctrl+-)", command=lambda: self.set_zoom(self.zoom / 1.2))
        m.add_separator()
        m.add_checkbutton(label="Show Grid", variable=self.show_grid_var,
                          command=self.draw_grid_overlay)
        m.add_command(label="Grid Size...", command=self.ask_grid_size)
        m.add_separator()
        m.add_command(label="Rebuild Display (F5)", command=self.apply_performance_settings)

        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="Image", menu=m)
        m.add_command(label="Resize Canvas...", command=self.resize_workspace)
        m.add_command(label="Scale Image...", command=self.scale_image)
        m.add_command(label="Rotate Arbitrary...", command=self.rotate_arbitrary)
        m.add_command(label="Offset (wrap)...", command=self.offset_image)
        m.add_command(label="Flatten All Layers", command=self.flatten_all)
        m.add_separator()
        m.add_command(label="Background Color...", command=self.set_background_color)
        m.add_separator()
        for label, kind in [("Flip Horizontal", "Flip Horizontal"),
                            ("Flip Vertical", "Flip Vertical"),
                            ("Rotate 90 CW", "Rotate 90 CW"),
                            ("Rotate 90 CCW", "Rotate 90 CCW")]:
            m.add_command(label=label, command=lambda k=kind: self.transform_canvas(k))

        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="Layer", menu=m)
        for label, cmd in [("New Layer (Ctrl+Shift+N)", self.add_layer),
                           ("Duplicate Layer", self.duplicate_layer),
                           ("Rename Layer", self.rename_layer),
                           ("Delete Layer", self.delete_layer)]:
            m.add_command(label=label, command=cmd)
        m.add_separator()
        m.add_command(label="Flip Horizontal", command=lambda: self.flip_active_layer("H"))
        m.add_command(label="Flip Vertical", command=lambda: self.flip_active_layer("V"))
        m.add_separator()
        mode_menu = tk.Menu(m, tearoff=0, bg=PANEL, fg=TEXT)
        for mode in BLEND_MODES:
            mode_menu.add_command(label=mode, command=lambda md=mode: self.set_layer_mode(md))
        m.add_cascade(label="Blend Mode", menu=mode_menu)
        m.add_separator()
        m.add_command(label="Move Up", command=self.move_layer_up)
        m.add_command(label="Move Down", command=self.move_layer_down)
        m.add_separator()
        m.add_command(label="Merge Visible", command=self.merge_visible_layers)

        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="Adjustments", menu=m)
        for label, effect in [
            ("Brightness / Contrast...", "Brightness/Contrast"),
            ("Color Saturation...", "Color Saturation"),
            ("Auto Contrast", "Auto Contrast"), ("Equalize", "Equalize"),
            ("Grayscale", "Grayscale"), ("Invert Colors", "Invert"),
            ("Sepia", "Sepia"), ("Posterize...", "Posterize"),
            ("Solarize...", "Solarize"), ("Hue Rotate...", "Hue Rotate"),
            ("Temperature...", "Temperature"), ("Vignette...", "Vignette"),
            ("Noise...", "Noise"), ("Colorize...", "Colorize"),
            ("Threshold...", "Threshold"), ("Levels...", "Levels"),
            ("Soften", "Soften"), ("Color Balance...", "Color Balance"),
            ("Duotone...", "Duotone"),
        ]:
            m.add_command(label=label, command=lambda e=effect: self.apply_effect(e))

        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="Effects", menu=m)
        for label, effect in [
            ("Gaussian Blur...", "Gaussian Blur..."), ("Gaussian Blur (quick)", "Blur"),
            ("Box Blur", "Box Blur"), ("Motion Blur...", "Motion Blur"),
            ("Fast Blur", "Fast Blur"), ("Median...", "Median"),
            ("Sharpen", "Sharpen"), ("Sharpen More", "Sharpen More"),
            ("Unsharp Mask...", "Unsharp"), ("Emboss", "Emboss"),
            ("Find Edges", "Edges"), ("Contour", "Contour"), ("Detail", "Detail"),
            ("Smooth", "Smooth"), ("Smooth More", "Smooth More"),
            ("Edge Enhance", "Edge Enhance"), ("Edge Enhance More", "Edge Enhance More"),
            ("Pixelize", "Pixelize"), ("Grain...", "Grain"),
            ("Noise Reduce", "Noise Reduce"), ("Reflect", "Reflect"),
            ("Półtony", "Halftone"), ("Bokeh...", "Bokeh"),
            ("Strengthen", "Strengthen"),
        ]:
            m.add_command(label=label, command=lambda e=effect: self.apply_effect(e))

    def build_main_toolbar(self):
        bar = tk.Frame(self.root, bg=BAR, height=48)
        bar.pack(side="top", fill="x")
        bar.pack_propagate(False)

        actions = [
            ("\U0001F4C4", self.new_image_dialog, "New Image..."),
            ("\U0001F4C2", self.open_image, "Open Image"),
            ("\U0001F4BE", self.quick_save, "Save"),
            ("|", None, ""),
            ("✂", self.cut_selection, "Cut"),
            ("\U0001F4CB", self.copy_selection, "Copy"),
            ("\U0001F4CC", self.paste_selection, "Paste"),
            ("|", None, ""),
            ("↶", self.undo, "Undo"), ("↷", self.redo, "Redo"),
            ("|", None, ""),
            ("▢", self.select_all, "Select All"), ("⌫", self.clear_selection, "Deselect"),
        ]
        for icon, command, tip in actions:
            if icon == "|":
                tk.Frame(bar, bg=BORDER, width=1).pack(side="left", fill="y", pady=7, padx=8)
                continue
            b = self.flat_button(bar, icon, command, width=3, tip=tip)
            b.pack(side="left", padx=1, pady=7)

        tk.Frame(bar, bg=BORDER, width=1).pack(side="left", fill="y", pady=7, padx=8)
        self.flat_button(bar, "−", lambda: self.set_zoom(self.zoom / 1.2),
                         width=3, tip="Zoom out").pack(side="left", padx=1)
        self.zoom_label = tk.Label(bar, text="100%", bg=BAR, fg="#ffffff",
                                   font=("Segoe UI", 9, "bold"), width=6)
        self.zoom_label.pack(side="left", padx=3)
        self.flat_button(bar, "+", lambda: self.set_zoom(self.zoom * 1.2),
                         width=3, tip="Zoom in").pack(side="left", padx=1)
        self.flat_button(bar, "Fit", self.fit_workspace, tip="Fit to window").pack(side="left", padx=4)

        tk.Label(bar, text="◆ Paintira 0.5v", bg=BAR, fg=ACCENT,
                 font=("Segoe UI", 10, "bold")).pack(side="right", padx=14)

    def show_tool_menu(self, event=None):
        menu = tk.Menu(self.root, tearoff=0, bg=PANEL, fg=TEXT,
                       activebackground=ACCENT, activeforeground="white")
        for name in self.tool_buttons:
            menu.add_command(label=name, command=lambda n=name: self.select_tool(n))
        try:
            menu.tk_popup(self.tool_options.winfo_rootx(),
                          self.tool_options.winfo_rooty() + self.tool_options.winfo_height())
        finally:
            menu.grab_release()

    def build_tool_options(self):
        if not hasattr(self, "tool_options"):
            self.tool_options = tk.Frame(self.root, bg=BAR, height=42)
            self.tool_options.pack(side="top", fill="x")
            self.tool_options.pack_propagate(False)
        for widget in self.tool_options.winfo_children():
            widget.destroy()

        frame = self.tool_options
        tool = self.current_tool
        tk.Label(frame, text="TOOLS:", bg=BAR, fg=TEXT_DIM,
                 font=("Segoe UI", 9, "bold")).pack(side="left", padx=(14, 4))
        self.flat_button(frame, "▾", self.show_tool_menu, width=3,
                         tip="Tools menu").pack(side="left", padx=(0, 8))
        tk.Label(frame, text=tool.upper(), bg=BAR, fg="#ffffff",
                 font=("Segoe UI", 9, "bold")).pack(side="left", padx=(0, 15))
        tk.Frame(frame, bg=BORDER, width=1).pack(side="left", fill="y", pady=7, padx=6)

        brush_like = tool in ("Brush", "Pencil", "Eraser", "Clone Stamp")
        shape_like = tool in SHAPE_TOOLS
        strength_tools = ("Smudge", "Dodge", "Burn", "Blur")

        if brush_like or shape_like or tool in strength_tools:
            tk.Label(frame, text="Size:", bg=BAR, fg=TEXT).pack(side="left", padx=(6, 3))
            size_spin = ttk.Spinbox(frame, from_=1, to=100, textvariable=self.size_var, width=5)
            size_spin.pack(side="left")
            size_spin.bind("<Return>", lambda e: self.update_brush_from_var())
            if brush_like:
                if tool != "Pencil":
                    tk.Label(frame, text="Hardness:", bg=BAR, fg=TEXT).pack(side="left", padx=(12, 3))
                    tk.Scale(frame, from_=0, to=100, orient="horizontal", variable=self.hardness_var,
                             bg=BAR, fg=TEXT, troughcolor=HEADER, highlightthickness=0,
                             length=75, showvalue=False).pack(side="left")
                    tk.Label(frame, textvariable=self.hardness_label_var, bg=BAR, fg=TEXT,
                             width=5).pack(side="left")
                tk.Label(frame, text="Spacing:", bg=BAR, fg=TEXT).pack(side="left", padx=(12, 3))
                ttk.Spinbox(frame, from_=1, to=200, textvariable=self.spacing_var,
                            width=4).pack(side="left")
            tk.Label(frame, text="Opacity:", bg=BAR, fg=TEXT).pack(side="left", padx=(12, 3))
            tk.Scale(frame, from_=0, to=100, orient="horizontal", variable=self.opacity_var,
                     bg=BAR, fg=TEXT, troughcolor=HEADER, highlightthickness=0,
                     length=75, showvalue=False).pack(side="left")
            tk.Label(frame, textvariable=self.opacity_label_var, bg=BAR, fg=TEXT,
                     width=5).pack(side="left")
            if tool in strength_tools:
                tk.Label(frame, text="Strength:", bg=BAR, fg=TEXT).pack(side="left", padx=(12, 3))
                tk.Scale(frame, from_=0, to=100, orient="horizontal", variable=self.strength_var,
                         bg=BAR, fg=TEXT, troughcolor=HEADER, highlightthickness=0,
                         length=75, showvalue=False).pack(side="left")
                tk.Label(frame, textvariable=self.strength_label_var, bg=BAR, fg=TEXT,
                         width=5).pack(side="left")
            if brush_like or tool in strength_tools:
                tk.Label(frame, text="Blend:", bg=BAR, fg=TEXT).pack(side="left", padx=(12, 3))
                ttk.Combobox(frame, values=BLEND_MODES,
                             state="readonly", textvariable=self.blend_var,
                             width=10).pack(side="left")
            if shape_like:
                tk.Label(frame, text="Fill:", bg=BAR, fg=TEXT).pack(side="left", padx=(12, 3))
                ttk.Combobox(frame, values=["Outline", "Filled"], state="readonly",
                             textvariable=self.fill_var, width=8).pack(side="left")
            if tool == "Clone Stamp":
                tk.Label(frame, text="Alt+click = source", bg=BAR,
                         fg=TEXT_DIM).pack(side="left", padx=10)
        elif tool == "Gradient":
            tk.Label(frame, text="Type:", bg=BAR, fg=TEXT).pack(side="left", padx=(6, 3))
            ttk.Combobox(frame, values=["Linear", "Radial"], state="readonly",
                         textvariable=self.gradient_type_var, width=8).pack(side="left")
            tk.Label(frame, text="Drag = direction", bg=BAR,
                     fg=TEXT_DIM).pack(side="left", padx=12)
        elif tool in ("Fill Bucket", "Magic Wand"):
            tk.Label(frame, text="Tolerance:", bg=BAR, fg=TEXT).pack(side="left", padx=(6, 3))
            ttk.Spinbox(frame, from_=0, to=255, textvariable=self.tolerance_var,
                        width=6).pack(side="left")
            tk.Label(frame, text="Kliknij obszar", bg=BAR,
                     fg=TEXT_DIM).pack(side="left", padx=12)
        elif tool == "Text":
            tk.Label(frame, text="Font size:", bg=BAR, fg=TEXT).pack(side="left", padx=(6, 3))
            ttk.Spinbox(frame, from_=6, to=96, textvariable=self.font_size_var,
                        width=5).pack(side="left")
            tk.Label(frame, text="Kliknij płótno, aby dodać tekst", bg=BAR,
                     fg=TEXT_DIM).pack(side="left", padx=12)
        elif tool == "Move":
            tk.Label(frame, text="Przeciągnij = ruch | Strzałki = nudge (Shift=10)",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)
        elif tool == "Eyedropper":
            tk.Label(frame, text="Lewy = główny | Prawy = wtórny",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)
        elif tool == "Pan":
            tk.Label(frame, text="Przeciągnij, aby przesuwać widok",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)
        elif tool == "Zoom":
            tk.Label(frame, text="Kliknij = zoom+ | Prawy = zoom−",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)
        else:
            tk.Label(frame, text="Przeciągnij, aby zaznaczyć",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)

    def setup_ui(self):
        self.create_menu()
        self.build_main_toolbar()
        self.build_tool_options()

        body = tk.Frame(self.root, bg=BG)
        body.pack(fill="both", expand=True)

        left_container = tk.Frame(body, bg=PANEL, width=312)
        left_container.pack(side="left", fill="y")
        left_container.pack_propagate(False)

        self.tool_strip = tk.Frame(left_container, bg=HEADER, width=64)
        self.tool_strip.pack(side="left", fill="y")
        self.tool_strip.pack_propagate(False)

        self.tool_canvas = tk.Canvas(self.tool_strip, width=60, bg=HEADER,
                                     highlightthickness=0)
        self.tool_sb = ttk.Scrollbar(self.tool_strip, orient="vertical",
                                      command=self.tool_canvas.yview)
        self.tool_inner = tk.Frame(self.tool_canvas, bg=HEADER)
        self.tool_inner.bind("<Configure>",
                             lambda e: self.tool_canvas.configure(
                                 scrollregion=self.tool_canvas.bbox("all")))
        self.tool_canvas.create_window((0, 0), window=self.tool_inner, anchor="nw")
        self.tool_canvas.configure(yscrollcommand=self.tool_sb.set)
        self.tool_canvas.pack(side="left", fill="both", expand=True)
        self.tool_sb.pack(side="right", fill="y")
        self.build_tool_strip()

        self.left_scroll = ScrollableFrame(left_container, bg=PANEL)
        self.left_scroll.pack(side="left", fill="both", expand=True)
        self.build_left_options(self.left_scroll.inner)

        center = tk.Frame(body, bg=WORK)
        center.pack(side="left", fill="both", expand=True)
        canvas_frame = tk.Frame(center, bg=BORDER)
        canvas_frame.pack(fill="both", expand=True, padx=5, pady=5)

        self.canvas = tk.Canvas(canvas_frame, bg="#1a1a20",
                                highlightthickness=0, cursor="none")
        self.canvas.grid(row=0, column=0, sticky="nsew")
        self.v_scroll = ttk.Scrollbar(canvas_frame, orient="vertical",
                                      command=self.canvas.yview)
        self.v_scroll.grid(row=0, column=1, sticky="ns")
        self.h_scroll = ttk.Scrollbar(canvas_frame, orient="horizontal",
                                      command=self.canvas.xview)
        self.h_scroll.grid(row=1, column=0, sticky="ew")
        self.canvas.configure(xscrollcommand=self.h_scroll.set,
                              yscrollcommand=self.v_scroll.set)
        canvas_frame.rowconfigure(0, weight=1)
        canvas_frame.columnconfigure(0, weight=1)

        for seq in ("<Button-1>", "<Button-3>"):
            self.canvas.bind(seq, self.start_paint)
        for seq in ("<B1-Motion>", "<B3-Motion>"):
            self.canvas.bind(seq, self.paint)
        for seq in ("<ButtonRelease-1>", "<ButtonRelease-3>"):
            self.canvas.bind(seq, self.stop_paint)
        self.canvas.bind("<Motion>", self.update_position)
        self.canvas.bind("<Enter>", self.update_position)
        self.canvas.bind("<Leave>", self.hide_cursor)
        self.canvas.bind("<MouseWheel>", self.mousewheel_zoom)
        self.canvas.bind("<Button-4>", self.mousewheel_zoom)
        self.canvas.bind("<Button-5>", self.mousewheel_zoom)

        self.status = tk.Frame(center, bg=BAR, height=32)
        self.status.pack(side="bottom", fill="x")
        self.status.pack_propagate(False)

        self.position_label = tk.Label(self.status, text="X:   0  Y:   0", bg=BAR,
                                       fg=TEXT, anchor="e", font=("Consolas", 9))
        self.position_label.pack(side="right", padx=14)
        tk.Label(self.status, text="Zoom:", bg=BAR, fg=TEXT_DIM,
                 font=("Segoe UI", 9)).pack(side="right", padx=(12, 0))
        self.zoom_slider = ttk.Scale(self.status, from_=10, to=500, orient="horizontal",
                                     command=self.zoom_from_slider, length=120)
        self._zoom_busy = True
        self.zoom_slider.set(100)
        self._zoom_busy = False
        self.zoom_slider.pack(side="right", padx=6)
        self.zoom_status_label = tk.Label(self.status, text="100%", bg=BAR,
                                          fg=TEXT, font=("Consolas", 9), width=6)
        self.zoom_status_label.pack(side="right", padx=(0, 6))
        self.status_label = tk.Label(self.status, text="", bg=BAR, fg=TEXT_DIM,
                                     anchor="w", font=("Segoe UI", 9))
        self.status_label.pack(side="left", padx=14)

        right_container = tk.Frame(body, bg=PANEL, width=310)
        right_container.pack(side="right", fill="y")
        right_container.pack_propagate(False)
        self.right_scroll = ScrollableFrame(right_container, bg=PANEL)
        self.right_scroll.pack(fill="both", expand=True)
        self.build_right_panels(self.right_scroll.inner)

        self.left_scroll.bind_children()
        self.right_scroll.bind_children()
        self._bind_tool_wheel(self.tool_inner)

    def _on_tool_wheel(self, event):
        if hasattr(event, "delta") and event.delta:
            amount = int(-1 * (event.delta / 120))
        else:
            amount = -1 if event.num == 4 else 1
        self.tool_canvas.yview_scroll(amount, "units")
        return "break"

    def _bind_tool_wheel(self, widget):
        widget.bind("<MouseWheel>", self._on_tool_wheel)
        widget.bind("<Button-4>", self._on_tool_wheel)
        widget.bind("<Button-5>", self._on_tool_wheel)
        for child in widget.winfo_children():
            self._bind_tool_wheel(child)

    def build_tool_strip(self):
        groups = [
            ("Selection", [("Rectangle Select", "▣"), ("Ellipse Select", "◉"),
                            ("Lasso", "⌁"), ("Magic Wand", "✧")]),
            ("Draw", [("Pencil", "✏"), ("Brush", "\U0001F58C"),
                      ("Eraser", "▨"), ("Clone Stamp", "⧉"),
                      ("Smudge", "☝"), ("Dodge", "◐"), ("Burn", "◑"),
                      ("Blur", "❋"), ("Gradient", "▦")]),
            ("Shape/Text", [("Line", "╱"), ("Rectangle", "▢"), ("Ellipse", "◯"),
                            ("Text", "T"), ("Fill Bucket", "\U0001FAA3")]),
            ("Modify", [("Move", "⤢"), ("Crop", "⌗"), ("Eyedropper", "◎"),
                        ("Pan", "✥"), ("Zoom", "\U0001F50D")]),
        ]
        self.tool_buttons = {}
        tk.Label(self.tool_inner, text="T", bg=HEADER, fg=ACCENT,
                 font=("Segoe UI", 8, "bold"), width=6).pack(pady=(6, 2))
        for gindex, (gname, tools) in enumerate(groups):
            if gindex > 0:
                tk.Frame(self.tool_inner, bg=BORDER, height=1).pack(fill="x", pady=3, padx=4)
            tk.Label(self.tool_inner, text=gname, bg=HEADER, fg=TEXT_DIM,
                     font=("Segoe UI", 7, "bold"), width=8).pack()
            for name, icon in tools:
                b = tk.Button(self.tool_inner, text=icon, width=3, height=1,
                              bg=PANEL, fg=TEXT, activebackground=ACCENT,
                              activeforeground="#ffffff", relief="flat", borderwidth=0,
                              font=("Segoe UI", 12), command=lambda n=name: self.select_tool(n))
                b.pack(pady=2, padx=4, fill="x")
                b.bind("<Enter>", lambda e, bt=b: bt.configure(bg=HOVER) if bt["bg"] == PANEL else None)
                b.bind("<Leave>", lambda e, bt=b: bt.configure(bg=PANEL) if bt["bg"] == HOVER else None)
                self.tool_buttons[name] = b
                self.create_tooltip(b, f"{name} ({self._hotkey_for(name)})")

    def _hotkey_for(self, name):
        for key, tool in TOOL_HOTKEYS.items():
            if tool == name:
                return key.upper()
        return ""

    def build_left_options(self, parent):
        body = self.make_section(parent, "COLORS")
        self._build_colors_section(body)

        body = self.make_section(parent, "WORKSPACE")
        dims = tk.Frame(body, bg=PANEL)
        dims.pack(fill="x", padx=10, pady=8)
        tk.Label(dims, text="Width:", bg=PANEL, fg=TEXT).grid(row=0, column=0, sticky="w")
        ttk.Spinbox(dims, from_=1, to=5000, textvariable=self.width_var,
                    width=7).grid(row=0, column=1, padx=3)
        tk.Label(dims, text="Height:", bg=PANEL, fg=TEXT).grid(row=1, column=0, sticky="w")
        ttk.Spinbox(dims, from_=1, to=5000, textvariable=self.height_var,
                    width=7).grid(row=1, column=1, padx=3)
        bg_row = tk.Frame(body, bg=PANEL)
        bg_row.pack(fill="x", padx=10, pady=2)
        tk.Label(bg_row, text="Background:", bg=PANEL, fg=TEXT).pack(side="left")
        self.bg_swatch = tk.Label(bg_row, bg=self.bg_color_var.get(), width=3,
                                  relief="groove", bd=1)
        self.bg_swatch.pack(side="left", padx=5)
        ttk.Button(bg_row, text="Choose", command=self.set_background_color).pack(side="left")
        self.flat_button(body, "Apply Canvas Size", self.resize_workspace).pack(fill="x", padx=10, pady=3)
        self.flat_button(body, "New Image...", self.new_image_dialog).pack(fill="x", padx=10, pady=3)

        grid_row = tk.Frame(body, bg=PANEL)
        grid_row.pack(fill="x", padx=10, pady=3)
        self.make_check(grid_row, "Grid", self.show_grid_var, self.draw_grid_overlay).pack(side="left")
        ttk.Spinbox(grid_row, from_=4, to=200, textvariable=self.grid_size_var,
                    width=5, command=self.draw_grid_overlay).pack(side="left", padx=6)

        self.build_brush_section(parent)
        self.build_selection_section(parent)
        self.build_workflow_section(parent)
        self.build_performance_section(parent)
        self.build_quick_effects(parent)

    def _build_colors_section(self, body):
        swatches = tk.Frame(body, bg=PANEL)
        swatches.pack(fill="x", padx=10, pady=(8, 2))

        self.primary_swatch = tk.Label(swatches, bg=self.current_color, width=4, height=2,
                                       relief="flat", bd=0,
                                       highlightbackground="#ffffff", highlightthickness=1)
        self.primary_swatch.pack(side="left", padx=(0, 6))
        self.primary_swatch.bind("<Button-1>", lambda e: self.choose_color("primary"))
        self.flat_button(swatches, "⇄", self.swap_colors, width=3).pack(side="left", padx=4)
        self.secondary_swatch = tk.Label(swatches, bg=self.secondary_color, width=4, height=2,
                                         relief="flat", bd=0,
                                         highlightbackground="#ffffff", highlightthickness=1)
        self.secondary_swatch.pack(side="left", padx=(6, 0))
        self.secondary_swatch.bind("<Button-1>", lambda e: self.choose_color("secondary"))

        self.wheel_canvas = tk.Canvas(body, width=WHEEL_SIZE, height=WHEEL_SIZE,
                                      bg=PANEL, highlightthickness=0,
                                      highlightbackground=BORDER)
        self.wheel_canvas.pack(pady=(4, 8))
        self.draw_color_wheel()
        self.wheel_canvas.bind("<Button-1>", self.pick_wheel_color)
        self.wheel_canvas.bind("<B1-Motion>", self.pick_wheel_color)

        rgb_frame = tk.Frame(body, bg=PANEL)
        rgb_frame.pack(fill="x", padx=10, pady=6)
        for row, (label, var) in enumerate([("R", self.r_var), ("G", self.g_var), ("B", self.b_var)]):
            tk.Label(rgb_frame, text=label, bg=PANEL, fg=TEXT, width=2).grid(
                row=row, column=0, sticky="w")
            spin = ttk.Spinbox(rgb_frame, from_=0, to=255, textvariable=var, width=4,
                               command=self.rgb_changed)
            spin.grid(row=row, column=1, padx=2, pady=1, sticky="w")
            spin.bind("<Return>", lambda e: self.rgb_changed())
        tk.Label(rgb_frame, text="Hex", bg=PANEL, fg=TEXT).grid(
            row=0, column=2, sticky="w", padx=(14, 2))
        hex_entry = ttk.Entry(rgb_frame, textvariable=self.hex_var, width=9)
        hex_entry.grid(row=0, column=3, columnspan=2, sticky="w")
        hex_entry.bind("<Return>", self.apply_hex_color)
        tk.Label(rgb_frame, text="A", bg=PANEL, fg=TEXT, width=2).grid(
            row=1, column=2, sticky="w", padx=(14, 2))
        ttk.Scale(rgb_frame, from_=0, to=255, orient="horizontal",
                  variable=self.alpha_var, length=72).grid(
            row=1, column=3, columnspan=2, sticky="w")

        self.build_recent_colors(body)

    def build_recent_colors(self, parent):
        row = tk.Frame(parent, bg=PANEL)
        row.pack(fill="x", padx=10, pady=(0, 8))
        tk.Label(row, text="Recent:", bg=PANEL, fg=TEXT_DIM,
                 font=("Segoe UI", 8)).pack(side="left", padx=(0, 4))
        self.recent_swatches = []
        for i in range(8):
            lab = tk.Label(row, width=2, height=1, bg=PANEL, relief="flat",
                           highlightbackground=BORDER, highlightthickness=1)
            lab.pack(side="left", padx=1)
            lab.bind("<Button-1>", lambda e, idx=i: self.pick_recent(idx))
            self.recent_swatches.append(lab)
        self.refresh_recent_swatches()

    def push_recent(self, color):
        color = color.upper()
        if color in self.recent_colors:
            self.recent_colors.remove(color)
        self.recent_colors.insert(0, color)
        del self.recent_colors[8:]
        self.refresh_recent_swatches()

    def pick_recent(self, index):
        if 0 <= index < len(self.recent_colors):
            self.set_color(self.recent_colors[index], "primary")

    def refresh_recent_swatches(self):
        if not self.recent_swatches:
            return
        for i, lab in enumerate(self.recent_swatches):
            if i < len(self.recent_colors):
                lab.configure(bg=self.recent_colors[i])
            else:
                lab.configure(bg=PANEL)

    def build_brush_section(self, parent):
        body = self.make_section(parent, "BRUSH / STROKE")
        row = tk.Frame(body, bg=PANEL)
        row.pack(fill="x", padx=10, pady=3)
        tk.Label(row, text="Shape:", bg=PANEL, fg=TEXT, width=10, anchor="w").pack(side="left")
        ttk.Combobox(row, values=["Round", "Square", "Diamond"], state="readonly",
                     textvariable=self.brush_shape_var, width=12).pack(side="left", padx=3)
        row = tk.Frame(body, bg=PANEL)
        row.pack(fill="x", padx=10, pady=3)
        tk.Label(row, text="Symmetry:", bg=PANEL, fg=TEXT, width=10, anchor="w").pack(side="left")
        ttk.Combobox(row, values=["None", "Mirror X", "Mirror Y", "Both", "Radial 4"],
                     state="readonly", textvariable=self.symmetry_var,
                     width=12).pack(side="left", padx=3)
        srow = self.add_scale_row(body, "Smoothing", self.smooth_var, 0, 100, length=100)
        tk.Label(srow, text="%", bg=PANEL, fg=TEXT_DIM).pack(side="left")

        self.brush_preview = tk.Canvas(body, width=64, height=64, bg=PANEL,
                                       highlightthickness=0)
        self.brush_preview.pack(pady=4)
        self.update_brush_preview()

        self.flat_button(body, "Reset Brush Defaults", self.reset_brush_defaults).pack(
            fill="x", padx=10, pady=4)

    def update_brush_preview(self):
        if self.brush_preview is None:
            return
        cv = self.brush_preview
        cv.delete("all")
        c = 32
        size = max(1, self.brush_size)
        hard = max(0, min(100, int(self.hardness_var.get())))
        shape = self.brush_shape_var.get()
        r = max(2, min(28, size * 0.5))
        if hard < 100:
            soft = min(30, r + (30 - r) * (100 - hard) / 100 * 0.55)
            if shape == "Square":
                cv.create_rectangle(c - soft, c - soft, c + soft, c + soft,
                                    outline="#6a6a6a", width=1, dash=(2, 2))
            elif shape == "Diamond":
                cv.create_polygon(c, c - soft, c + soft, c, c, c + soft, c - soft, c,
                                  outline="#6a6a6a", width=1, dash=(2, 2), fill="")
            else:
                cv.create_oval(c - soft, c - soft, c + soft, c + soft,
                               outline="#6a6a6a", width=1, dash=(2, 2))
        outline = ACCENT
        if shape == "Square":
            cv.create_rectangle(c - r, c - r, c + r, c + r, outline=outline, width=2)
        elif shape == "Diamond":
            cv.create_polygon(c, c - r, c + r, c, c, c + r, c - r, c,
                              outline=outline, width=2, fill="")
        else:
            cv.create_oval(c - r, c - r, c + r, c + r, outline=outline, width=2)
        cv.create_text(c, 60, text=f"{size}px · {hard}%", fill=TEXT_DIM,
                       font=("Segoe UI", 7))

    def build_selection_section(self, parent):
        body = self.make_section(parent, "SELECTION")
        frow = self.add_spin_row(body, "Feather", self.feather_var, 0, 40, width=6)
        tk.Label(frow, text="px", bg=PANEL, fg=TEXT_DIM).pack(side="left")
        self.make_check(body, "Anti-alias selection", self.antialias_var).pack(fill="x", padx=10, pady=2)
        self.make_check(body, "Copy merged (visible)", self.copy_merged_var).pack(fill="x", padx=10, pady=2)
        self.make_check(body, "Paste at cursor", self.paste_at_cursor_var).pack(fill="x", padx=10, pady=2)
        self.make_check(body, "Paste as new layer", self.paste_new_layer_var).pack(fill="x", padx=10, pady=2)
        buttons = tk.Frame(body, bg=PANEL)
        buttons.pack(fill="x", padx=10, pady=5)
        for text, cmd in [
            ("+2", lambda: self.modify_selection("Expand")),
            ("−2", lambda: self.modify_selection("Shrink")),
            ("Invert", lambda: self.modify_selection("Invert")),
            ("Feather", lambda: self.modify_selection("Feather")),
            ("All", self.select_all), ("None", self.clear_selection),
        ]:
            self.flat_button(buttons, text, cmd, width=5).pack(side="left", padx=1)

    def build_workflow_section(self, parent):
        body = self.make_section(parent, "WORKFLOW")
        row = tk.Frame(body, bg=PANEL)
        row.pack(fill="x", padx=10, pady=3)
        tk.Label(row, text="Typ:", bg=PANEL, fg=TEXT, width=12, anchor="w").pack(side="left")
        ttk.Combobox(row, values=["Blur", "Brush", "Gradient", "Sharpen",
                                  "Grayscale", "Invert", "Sepia"], state="readonly",
                     textvariable=self.workflow_type_var, width=12).pack(side="left", padx=3)
        ttk.Button(body, text="Wykonaj", command=self.run_workflow).pack(fill="x", padx=10, pady=3)

    def run_workflow(self):
        actions = {
            "Blur": lambda: self.apply_effect("Gaussian Blur..."),
            "Brush": lambda: self.select_tool("Brush"),
            "Gradient": lambda: self.select_tool("Gradient"),
            "Sharpen": lambda: self.apply_effect("Sharpen"),
            "Grayscale": lambda: self.apply_effect("Grayscale"),
            "Invert": lambda: self.apply_effect("Invert"),
            "Sepia": lambda: self.apply_effect("Sepia"),
        }
        action = actions.get(self.workflow_type_var.get())
        if action:
            action()

    def build_performance_section(self, parent):
        body = self.make_section(parent, "PERFORMANCE")
        self.make_check(body, "Fast downscale (BOX)", self.fast_render_var,
                        self.apply_performance_settings).pack(fill="x", padx=10, pady=1)
        self.make_check(body, "Smooth upscale", self.smooth_upscale_var,
                        self.apply_performance_settings).pack(fill="x", padx=10, pady=1)
        self.make_check(body, "Checkerboard", self.show_checker_var,
                        self.apply_performance_settings).pack(fill="x", padx=10, pady=1)
        self.make_check(body, "Brush cursor", self.show_cursor_var,
                        self.on_cursor_option_changed).pack(fill="x", padx=10, pady=1)
        row = self.add_spin_row(body, "Max display", self.max_mp_var, 4, 64,
                                apply_label="Apply", command=self.apply_performance_settings)
        tk.Label(row, text="MP", bg=PANEL, fg=TEXT_DIM).pack(side="left")
        self.add_spin_row(body, "History limit", self.history_limit_var, 5, 100,
                          apply_label="Apply", command=self.apply_performance_settings)
        row = self.add_spin_row(body, "Frame delay", self.frame_delay_var, 0, 50,
                                apply_label="Apply", command=self.apply_performance_settings)
        tk.Label(row, text="ms", bg=PANEL, fg=TEXT_DIM).pack(side="left")
        tk.Label(body, textvariable=self.perf_info_var, bg=PANEL, fg=TEXT_DIM,
                 font=("Consolas", 8), anchor="w", justify="left",
                 wraplength=230).pack(fill="x", padx=10, pady=5)
        self.flat_button(body, "Rebuild Display", self.apply_performance_settings).pack(
            fill="x", padx=10, pady=3)

    def build_quick_effects(self, parent):
        body = self.make_section(parent, "QUICK EFFECTS")
        self.add_spin_row(body, "Blur radius", self.blur_radius_var, 0, 20,
                          apply_label="Apply", command=lambda: self.apply_effect("Gaussian Blur..."))
        self.add_spin_row(body, "Posterize", self.posterize_bits_var, 1, 8,
                          apply_label="Apply", command=lambda: self.apply_effect("Posterize"))
        self.add_spin_row(body, "Solarize", self.solarize_var, 0, 255,
                          apply_label="Apply", command=lambda: self.apply_effect("Solarize"))
        self.add_spin_row(body, "Threshold", self.threshold_var, 0, 255,
                          apply_label="Apply", command=lambda: self.apply_effect("Threshold"))
        self.add_scale_row(body, "Hue", self.hue_var, -180, 180,
                           apply_label="Apply", command=lambda: self.apply_effect("Hue Rotate"))
        self.add_scale_row(body, "Temp", self.temp_var, -100, 100,
                           apply_label="Apply", command=lambda: self.apply_effect("Temperature"))
        self.add_scale_row(body, "Vignette", self.vignette_var, 0, 100,
                           apply_label="Apply", command=lambda: self.apply_effect("Vignette"))
        self.add_scale_row(body, "Noise", self.noise_var, 0, 100,
                           apply_label="Apply", command=lambda: self.apply_effect("Noise"))
        grid = tk.Frame(body, bg=PANEL)
        grid.pack(fill="x", padx=10, pady=6)
        quick = [("AutoContrast", "Auto Contrast"), ("Equalize", "Equalize"),
                 ("Detail", "Detail"), ("Smooth", "Smooth"),
                 ("Edges+", "Edge Enhance"), ("Contour", "Contour"),
                 ("BoxBlur", "Box Blur"), ("Pixelize", "Pixelize")]
        for i, (label, effect) in enumerate(quick):
            self.flat_button(grid, label, lambda e=effect: self.apply_effect(e),
                             width=11).grid(row=i // 2, column=i % 2, padx=2, pady=2, sticky="ew")
        grid.columnconfigure(0, weight=1)
        grid.columnconfigure(1, weight=1)

    def build_right_panels(self, parent):
        notebook = ttk.Notebook(parent)
        notebook.pack(fill="both", expand=True)

        layers_tab = tk.Frame(notebook, bg=PANEL)
        notebook.add(layers_tab, text="  Layers  ")

        self.layer_list_frame = tk.Frame(layers_tab, bg=PANEL)
        self.layer_list_frame.pack(fill="x", padx=4, pady=(4, 6))
        lb = tk.Frame(layers_tab, bg=PANEL)
        lb.pack(fill="x", padx=6, pady=4)
        for text, command, tip in [
            ("+", self.add_layer, "New layer"),
            ("⧉", self.duplicate_layer, "Duplicate layer"),
            ("−", self.delete_layer, "Delete layer"),
            ("▲", self.move_layer_up, "Move up"),
            ("▼", self.move_layer_down, "Move down"),
            ("👁", self.toggle_layer_visibility, "Toggle visibility"),
            ("✎", self.rename_layer, "Rename"),
        ]:
            self.flat_button(lb, text, command, width=3, tip=tip).pack(side="left", padx=1)

        op_frame = tk.Frame(layers_tab, bg=PANEL)
        op_frame.pack(fill="x", padx=6, pady=3)
        tk.Label(op_frame, text="Opacity:", bg=PANEL, fg=TEXT).pack(side="left")
        op_scale = tk.Scale(op_frame, from_=0, to=100, orient="horizontal",
                            variable=self.layer_opacity_var,
                            command=self.preview_layer_opacity,
                            bg=PANEL, fg=TEXT, troughcolor=HEADER,
                            highlightthickness=0, length=110, showvalue=False)
        op_scale.pack(side="left", padx=4)
        op_scale.bind("<ButtonRelease-1>", self.commit_layer_opacity)
        op_scale.bind("<KeyRelease>", self.commit_layer_opacity)
        tk.Label(op_frame, textvariable=self.layer_opacity_label_var,
                 bg=PANEL, fg=TEXT, width=5).pack(side="left")

        mode_frame = tk.Frame(layers_tab, bg=PANEL)
        mode_frame.pack(fill="x", padx=6, pady=3)
        tk.Label(mode_frame, text="Blend:", bg=PANEL, fg=TEXT).pack(side="left")
        mode_cb = ttk.Combobox(mode_frame, values=BLEND_MODES, state="readonly",
                               textvariable=self.layer_mode_var, width=12)
        mode_cb.pack(side="left", padx=4)
        mode_cb.bind("<<ComboboxSelected>>", lambda e: self.set_layer_mode(self.layer_mode_var.get()))

        self.flat_button(layers_tab, "Merge Visible Layers", self.merge_visible_layers).pack(
            fill="x", padx=6, pady=8)

        history_tab = tk.Frame(notebook, bg=PANEL)
        notebook.add(history_tab, text="  History  ")
        self.history_list = tk.Listbox(history_tab, bg=HEADER, fg=TEXT,
                                       selectbackground=ACCENT, height=10,
                                       borderwidth=0, highlightthickness=0,
                                       font=("Segoe UI", 9))
        self.history_list.pack(fill="both", expand=True, padx=6, pady=6)
        hb = tk.Frame(history_tab, bg=PANEL)
        hb.pack(fill="x", padx=6, pady=(0, 8))
        self.flat_button(hb, "↶ Undo", self.undo).pack(side="left", padx=2)
        self.flat_button(hb, "Redo ↷", self.redo).pack(side="left", padx=2)

        info_tab = tk.Frame(notebook, bg=PANEL)
        notebook.add(info_tab, text="  Info  ")
        self.info_label = tk.Label(info_tab, textvariable=self.info_text_var,
                                   bg=PANEL, fg=TEXT, justify="left", anchor="nw",
                                   font=("Consolas", 9), wraplength=260)
        self.info_label.pack(fill="both", expand=True, padx=10, pady=10)

        if hasattr(self, "right_scroll"):
            self.right_scroll.bind_widget(notebook)

    def draw_color_wheel(self):
        self.wheel_photo = ImageTk.PhotoImage(make_color_wheel_image(WHEEL_SIZE))
        self.wheel_canvas.delete("all")
        self.wheel_canvas.create_image(0, 0, anchor="nw", image=self.wheel_photo)

    def pick_wheel_color(self, event):
        dx, dy = event.x - WHEEL_CENTER, event.y - WHEEL_CENTER
        distance = math.hypot(dx, dy)
        if distance > WHEEL_RADIUS:
            return
        hue = (math.atan2(-dy, dx) / math.tau) % 1.0
        saturation = min(1.0, distance / WHEEL_RADIUS)
        r, g, b = colorsys.hsv_to_rgb(hue, saturation, 1.0)
        color = "#%02X%02X%02X" % tuple(int(v * 255) for v in (r, g, b))
        self.set_color(color, "secondary" if event.state & SHIFT_MASK else "primary")

    def set_color(self, color, which="primary"):
        color = color.upper()
        if which == "secondary":
            self.secondary_color = color
            if hasattr(self, "secondary_swatch"):
                self.secondary_swatch.configure(bg=color)
            return
        self.current_color = color
        self.hex_var.set(color)
        if hasattr(self, "primary_swatch"):
            self.primary_swatch.configure(bg=color)
        r, g, b = ImageColor.getcolor(color, "RGB")
        self.r_var.set(str(r))
        self.g_var.set(str(g))
        self.b_var.set(str(b))
        self.push_recent(color)

    def choose_color(self, which="primary"):
        initial = self.secondary_color if which == "secondary" else self.current_color
        title = "Choose secondary color" if which == "secondary" else "Choose primary color"
        result = colorchooser.askcolor(color=initial, title=title)
        if result and result[1]:
            self.set_color(result[1], which)

    def swap_colors(self):
        self.current_color, self.secondary_color = self.secondary_color, self.current_color
        self.set_color(self.current_color, "primary")
        self.set_color(self.secondary_color, "secondary")

    def rgb_changed(self):
        try:
            r, g, b = int(self.r_var.get()), int(self.g_var.get()), int(self.b_var.get())
            self.set_color("#%02X%02X%02X" % (r, g, b))
        except ValueError:
            pass

    def apply_hex_color(self, event=None):
        value = self.hex_var.get().strip()
        if not value.startswith("#"):
            value = "#" + value
        try:
            if len(value) != 7:
                raise ValueError
            int(value[1:], 16)
            self.set_color(value)
        except ValueError:
            messagebox.showerror("Invalid Input", "Enter a valid HEX color, e.g. #FF8800.")

    def sync_bg_swatch(self):
        if hasattr(self, "bg_swatch"):
            self.bg_swatch.configure(bg=self.bg_color_var.get())

    def update_brush_from_var(self):
        try:
            self.brush_size = max(1, min(100, int(self.size_var.get())))
        except (ValueError, tk.TclError):
            pass

    def reset_brush_defaults(self):
        self.brush_shape_var.set("Round")
        self.smooth_var.set(0)
        self.symmetry_var.set("None")
        self.hardness_var.set(100)
        self.spacing_var.set(15)
        self.opacity_var.set(100)
        self.alpha_var.set(255)
        self.strength_var.set(50)
        self.size_var.set("8")
        self.update_brush_preview()

    def get_text_font(self):
        try:
            size = max(1, int(self.font_size_var.get()))
        except (TypeError, ValueError, tk.TclError):
            size = 12
        for name in ("arial.ttf", "SegoeUI.ttf", "DejaVuSans.ttf", "LiberationSans-Regular.ttf"):
            try:
                return ImageFont.truetype(name, size)
            except OSError:
                continue
        return ImageFont.load_default()

    def get_draw_color(self, eraser=False, button=None):
        if eraser:
            return (0, 0, 0, 0)
        if button is None:
            button = self.stroke_button
        color = self.secondary_color if button == 3 else self.current_color
        r, g, b, _ = ImageColor.getcolor(color, "RGBA")
        alpha = int(self.alpha_var.get() * self.opacity_var.get() / 100)
        return (r, g, b, max(0, min(255, alpha)))

    def sample_pixel(self, x, y):
        acc = [0, 0, 0, 0]
        for layer in self.layers:
            if not layer["visible"]:
                continue
            try:
                p = layer["image"].getpixel((x, y))
            except Exception:
                continue
            sa = p[3] * int(layer.get("opacity", 255)) // 255
            if sa <= 0:
                continue
            da = acc[3]
            out_a = sa + da * (255 - sa) // 255
            if out_a <= 0:
                continue
            acc[0] = (p[0] * sa + acc[0] * da * (255 - sa) // 255) // out_a
            acc[1] = (p[1] * sa + acc[1] * da * (255 - sa) // 255) // out_a
            acc[2] = (p[2] * sa + acc[2] * da * (255 - sa) // 255) // out_a
            acc[3] = out_a
        return (acc[0], acc[1], acc[2], acc[3])

    def resample_for_zoom(self):
        if self.zoom >= 1.0:
            return RESAMPLE_BILINEAR if self.smooth_upscale_var.get() else RESAMPLE_NEAR
        return RESAMPLE_BOX if self.fast_render_var.get() else RESAMPLE_LANCZOS

    def layer_for_composite(self, layer, size=None, resample=None):
        raw = layer["image"]
        if size is not None and raw.size != size:
            return raw.resize(size, resample or self.resample_for_zoom())
        return raw

    def _top_with_opacity(self, img, opacity):
        if opacity >= 255:
            return img
        out = img.copy()
        out.putalpha(ImageChops.multiply(out.getchannel("A"),
                                         Image.new("L", out.size, opacity)))
        return out

    def _compose_layer_over(self, base, top, opacity, mode):
        fg = self._top_with_opacity(top, opacity)
        if mode == "Normal" or fg.getbbox() is None:
            base.alpha_composite(fg)
            return base
        try:
            blended = self.blend_rgb(base.convert("RGB"), fg.convert("RGB"),
                                     mode).convert("RGBA")
            blended.putalpha(fg.getchannel("A"))
            base.alpha_composite(blended)
        except Exception:
            base.alpha_composite(fg)
        return base

    def composite_image(self):
        result = Image.new("RGBA", (self.workspace_width, self.workspace_height), (0, 0, 0, 0))
        for layer in self.layers:
            if layer["visible"]:
                self._compose_layer_over(result, self.layer_for_composite(layer),
                                         int(layer.get("opacity", 255)),
                                         layer.get("mode", "Normal"))
        return result

    def composite_scaled(self, size):
        res = self.resample_for_zoom()
        result = Image.new("RGBA", size, (0, 0, 0, 0))
        for layer in self.layers:
            if layer["visible"]:
                self._compose_layer_over(result, self.layer_for_composite(layer, size, res),
                                         int(layer.get("opacity", 255)),
                                         layer.get("mode", "Normal"))
        return result

    def checker_phase_bytes(self, ox, oy):
        key = (ox % CHECKER_PERIOD, oy % CHECKER_PERIOD)
        cached = self.checker_phase_cache.get(key)
        if cached is not None:
            return cached
        rows = []
        for y in range(CHECKER_PERIOD):
            gy = (oy + y) // CHECKER_TILE
            row = bytearray()
            for x in range(CHECKER_PERIOD):
                gx = (ox + x) // CHECKER_TILE
                value = 220 if (gx + gy) % 2 == 0 else 255
                row.extend((value, value, value))
            rows.append(bytes(row))
        if len(self.checker_phase_cache) > 300:
            self.checker_phase_cache.clear()
        self.checker_phase_cache[key] = rows
        return rows

    def make_checker(self, size, offset=(0, 0)):
        w, h = size
        if not self.show_checker_var.get():
            return Image.new("RGB", (w, h), (255, 255, 255))
        rows = self.checker_phase_bytes(int(offset[0]), int(offset[1]))
        row_len = w * 3
        reps_x = (w + CHECKER_PERIOD - 1) // CHECKER_PERIOD
        block = b"".join((r * reps_x)[:row_len] for r in rows)
        reps_y = (h + CHECKER_PERIOD - 1) // CHECKER_PERIOD
        data = (block * reps_y)[:row_len * h]
        return Image.frombytes("RGB", (w, h), data)

    def zoom_cap(self):
        pixels = max(1, self.workspace_width * self.workspace_height)
        return max(0.1, min(5.0, math.sqrt(self.max_display_pixels / pixels)))

    def clamp_current_zoom(self):
        cap = self.zoom_cap()
        if self.zoom > cap + 0.000001:
            self.zoom = cap
            self.sync_zoom_ui()
            return True
        return False

    def rebuild_display(self):
        if not hasattr(self, "canvas"):
            return
        self.cancel_pending_display()
        self.clamp_current_zoom()
        scaled_size = (max(1, int(self.workspace_width * self.zoom)),
                       max(1, int(self.workspace_height * self.zoom)))
        merged = self.composite_scaled(scaled_size)
        checker = self.make_checker(scaled_size)
        checker.paste(merged.convert("RGB"), mask=merged.getchannel("A"))

        self.display_rgb = checker
        self.display_size = scaled_size
        self.tk_image = ImageTk.PhotoImage(checker)
        self._photo_paste_obj = None
        self._photo_paste_mode = None
        self._photo_paste_kw = None

        if self.image_item is None:
            self.image_item = self.canvas.create_image(0, 0, anchor="nw", image=self.tk_image)
        else:
            self.canvas.itemconfigure(self.image_item, image=self.tk_image)
        self.canvas.configure(scrollregion=(0, 0, scaled_size[0], scaled_size[1]))
        self.draw_grid_overlay()
        self.redraw_selection_overlay()
        self.raise_overlays()

    display_image = rebuild_display

    def draw_grid_overlay(self):
        if not hasattr(self, "canvas"):
            return
        self.canvas.delete("grid_overlay")
        if not self.show_grid_var.get():
            return
        try:
            step = max(4, int(self.grid_size_var.get())) * self.zoom
        except (ValueError, tk.TclError):
            step = 32 * self.zoom
        w, h = self.display_size
        step = max(step, max(w, h, 1) / 350.0)
        x = 0.0
        while x <= w:
            self.canvas.create_line(x, 0, x, h, fill="#3a3a48",
                                    tags=("grid_overlay",))
            x += step
        y = 0.0
        while y <= h:
            self.canvas.create_line(0, y, w, y, fill="#3a3a48",
                                    tags=("grid_overlay",))
            y += step

    def ask_grid_size(self):
        val = simpledialog.askinteger("Grid Size", "Grid size (px):",
                                      initialvalue=int(self.grid_size_var.get()),
                                      minvalue=4, maxvalue=200)
        if val:
            self.grid_size_var.set(str(val))
            self.draw_grid_overlay()

    def get_photo_paste_mode(self):
        if self._photo_paste_obj is self.tk_image and self._photo_paste_mode is not None:
            return self._photo_paste_mode
        paste = getattr(self.tk_image, "paste", None)
        mode, kw = "rebuild", None
        if paste is not None:
            try:
                sig = inspect.signature(paste)
            except (TypeError, ValueError):
                sig = None
            if sig is not None:
                def can_bind(*args, **kwargs):
                    try:
                        sig.bind(*args, **kwargs)
                        return True
                    except TypeError:
                        return False
                for candidate in ("to", "box", "to_coords"):
                    if can_bind(None, **{candidate: None}):
                        kw, mode = candidate, "keyword"
                        break
                if mode != "keyword" and can_bind(None, None):
                    mode = "pos"
            else:
                mode = "pos"
        self._photo_paste_obj = self.tk_image
        self._photo_paste_mode = mode
        self._photo_paste_kw = kw
        return mode

    def paste_tk_image(self, image, box):
        to4 = tuple(int(v) for v in box)
        to2 = (to4[0], to4[1])
        mode = self.get_photo_paste_mode()
        try:
            if mode == "keyword":
                try:
                    self.tk_image.paste(image, **{self._photo_paste_kw: to4})
                except TypeError:
                    self.tk_image.paste(image, **{self._photo_paste_kw: to2})
            elif mode == "pos":
                try:
                    self.tk_image.paste(image, to4)
                except TypeError:
                    self.tk_image.paste(image, to2)
            else:
                raise RuntimeError("No compatible PhotoImage.paste() signature")
        except Exception:
            self.rebuild_display()

    def update_display_region(self, box, raise_overlay=True):
        if self.display_rgb is None or self.tk_image is None:
            self.rebuild_display()
            return
        x0, y0, x1, y1 = box
        x0, y0 = max(0, int(x0)), max(0, int(y0))
        x1 = min(self.workspace_width, int(x1))
        y1 = min(self.workspace_height, int(y1))
        if x1 <= x0 or y1 <= y0:
            return
        sx0, sy0 = int(x0 * self.zoom), int(y0 * self.zoom)
        sx1 = min(self.display_size[0], int(x1 * self.zoom))
        sy1 = min(self.display_size[1], int(y1 * self.zoom))
        if sx1 <= sx0 or sy1 <= sy0:
            return

        target_size = (sx1 - sx0, sy1 - sy0)
        patch = Image.new("RGBA", target_size, (0, 0, 0, 0))
        resample = self.resample_for_zoom()
        source_box = (x0, y0, x1, y1)
        for layer in self.layers:
            if not layer["visible"]:
                continue
            raw = layer["image"]
            scaled_crop = raw if raw.size == target_size and source_box == (0, 0, self.workspace_width, self.workspace_height) else raw.resize(
                target_size, resample, box=source_box
            )
            self._compose_layer_over(patch, scaled_crop,
                                     int(layer.get("opacity", 255)),
                                     layer.get("mode", "Normal"))

        checker = self.make_checker(target_size, (sx0, sy0))
        checker.paste(patch.convert("RGB"), mask=patch.getchannel("A"))
        self.display_rgb.paste(checker, (sx0, sy0))
        self.paste_tk_image(checker, (sx0, sy0, sx1, sy1))
        if raise_overlay:
            self.raise_overlays()

    def queue_display_update(self, box):
        if not box:
            return
        self._pending_dirty = union_boxes(self._pending_dirty, box)
        if self._pending_timer is not None:
            return
        try:
            delay = max(0, int(self.frame_delay_var.get()))
        except (ValueError, tk.TclError):
            delay = 33
        if delay == 0:
            self._pending_timer = self.root.after_idle(self.flush_pending_display)
        else:
            self._pending_timer = self.root.after(delay, self.flush_pending_display)

    def flush_pending_display(self):
        self._pending_timer = None
        box = self._pending_dirty
        self._pending_dirty = None
        if not box:
            return
        w = box[2] - box[0]
        h = box[3] - box[1]
        total = self.workspace_width * self.workspace_height
        if total > 0 and w * h > total * 0.88:
            self.rebuild_display()
            return
        self.update_display_region(box, raise_overlay=True)

    def cancel_pending_display(self):
        if self._pending_timer is not None:
            try:
                self.root.after_cancel(self._pending_timer)
            except tk.TclError:
                pass
            self._pending_timer = None
        self._pending_dirty = None

    def flush_display_now(self):
        if self._pending_timer is not None:
            try:
                self.root.after_cancel(self._pending_timer)
            except tk.TclError:
                pass
            self._pending_timer = None
        self.flush_pending_display()

    def ensure_cursor_items(self):
        if self.cursor_items:
            return
        common = dict(tags=("brush_cursor",), state="hidden")
        try:
            self.cursor_items = [
                self.canvas.create_oval(0, 0, 0, 0, outline="#000000", width=3, **common),
                self.canvas.create_oval(0, 0, 0, 0, outline="#ffffff", width=1,
                                        dash=(2, 2), **common),
                self.canvas.create_line(0, 0, 0, 0, fill="#000000", width=3, **common),
                self.canvas.create_line(0, 0, 0, 0, fill="#000000", width=3, **common),
                self.canvas.create_line(0, 0, 0, 0, fill="#ffffff", width=1, **common),
                self.canvas.create_line(0, 0, 0, 0, fill="#ffffff", width=1, **common),
            ]
        except tk.TclError:
            for item in self.cursor_items:
                try:
                    self.canvas.delete(item)
                except tk.TclError:
                    pass
            self.cursor_items = []
            raise
        self.canvas.tag_raise("brush_cursor")

    def raise_overlays(self):
        try:
            self.canvas.tag_raise("grid_overlay")
            self.canvas.tag_raise("selection_overlay")
            self.canvas.tag_raise("brush_cursor")
        except tk.TclError:
            pass

    def update_cursor(self, event):
        if not self.show_cursor_var.get() or event is None:
            self.hide_cursor()
            return
        self.ensure_cursor_items()
        x, y = self.canvas.canvasx(event.x), self.canvas.canvasy(event.y)
        r = max(2, (self.brush_size * self.zoom) / 2)
        outer, inner, h1b, h2b, h1w, h2w = self.cursor_items
        self.canvas.coords(outer, x - r - 1, y - r - 1, x + r + 1, y + r + 1)
        self.canvas.coords(inner, x - r, y - r, x + r, y + r)
        self.canvas.itemconfigure(outer, state="normal")
        self.canvas.itemconfigure(inner, state="normal")
        cross = self.current_tool in ("Pan", "Zoom", "Move")
        if cross:
            self.canvas.coords(h1b, x - 6, y, x + 6, y)
            self.canvas.coords(h2b, x, y - 6, x, y + 6)
            self.canvas.coords(h1w, x - 5, y, x + 5, y)
            self.canvas.coords(h2w, x, y - 5, x, y + 5)
        for item in (h1b, h2b, h1w, h2w):
            self.canvas.itemconfigure(item, state="normal" if cross else "hidden")
        self.cursor_id = True

    def hide_cursor(self, event=None):
        for item in self.cursor_items:
            try:
                self.canvas.itemconfigure(item, state="hidden")
            except tk.TclError:
                pass
        self.cursor_id = False

    def on_cursor_option_changed(self):
        if not self.show_cursor_var.get():
            self.hide_cursor()
        self.apply_performance_settings()

    def redraw_selection_overlay(self):
        if not hasattr(self, "canvas"):
            return
        self.canvas.delete("selection_overlay")
        if not self.selection_box:
            return
        x0, y0, x1, y1 = [v * self.zoom for v in self.selection_box]
        shape = self.selection_shape
        poly = None
        if shape == "Lasso" and self.selection_points and len(self.selection_points) >= 3:
            poly = []
            for px, py in self.selection_points:
                poly.extend((px * self.zoom, py * self.zoom))
            poly.extend(poly[:2])
        for offset, color in ((0, "#000000"), (1, "#ffffff")):
            if poly is not None:
                shifted = [value + (offset if i % 2 == 0 else 0)
                           for i, value in enumerate(poly)]
                self.canvas.create_line(*shifted, fill=color, width=1, dash=(4, 4),
                                        tags=("selection_overlay",))
            elif shape == "Ellipse Select":
                self.canvas.create_oval(x0 + offset, y0, x1 + offset, y1,
                                        outline=color, width=1, dash=(4, 4),
                                        tags=("selection_overlay",))
            else:
                self.canvas.create_rectangle(x0 + offset, y0, x1 + offset, y1,
                                             outline=color, width=1, dash=(4, 4),
                                             tags=("selection_overlay",))
        self.raise_overlays()

    def canvas_to_image(self, event):
        x = int(self.canvas.canvasx(event.x) / self.zoom)
        y = int(self.canvas.canvasy(event.y) / self.zoom)
        return (max(0, min(self.workspace_width - 1, x)),
                max(0, min(self.workspace_height - 1, y)))

    def sync_zoom_ui(self, move_slider=True):
        percent = int(round(self.zoom * 100))
        self.zoom_var.set(f"{percent}%")
        if hasattr(self, "zoom_label"):
            self.zoom_label.configure(text=self.zoom_var.get())
        if hasattr(self, "zoom_status_label"):
            self.zoom_status_label.configure(text=self.zoom_var.get())
        if move_slider and hasattr(self, "zoom_slider"):
            was = self._zoom_busy
            self._zoom_busy = True
            try:
                self.zoom_slider.set(percent)
            finally:
                self._zoom_busy = was

    def set_zoom(self, value, from_slider=False, force=False):
        if self._zoom_busy:
            return
        try:
            requested = float(value)
        except (TypeError, ValueError):
            return
        new_zoom = max(0.1, min(requested, self.zoom_cap()))
        if not force and abs(new_zoom - self.zoom) < 0.0001:
            if not from_slider:
                self.sync_zoom_ui()
            return
        self._zoom_busy = True
        try:
            self.zoom = new_zoom
            self.sync_zoom_ui(move_slider=not from_slider)
            self.rebuild_display()
            self.update_status()
        finally:
            self._zoom_busy = False

    def zoom_from_slider(self, value):
        self.set_zoom(float(value) / 100.0, from_slider=True)

    def fit_workspace(self):
        self.root.update_idletasks()
        aw = max(100, self.canvas.winfo_width() - 20)
        ah = max(100, self.canvas.winfo_height() - 20)
        self.set_zoom(min(aw / self.workspace_width, ah / self.workspace_height, 1.0))

    def mousewheel_zoom(self, event):
        if event.state & CTRL_MASK:
            factor = 1.1 if event.delta > 0 else 1 / 1.1
            self.set_zoom(self.zoom * factor)
        elif hasattr(event, "num") and event.num in (4, 5):
            if event.state & SHIFT_MASK:
                self.canvas.xview_scroll(-1 if event.num == 4 else 1, "units")
            else:
                self.canvas.yview_scroll(-1 if event.num == 4 else 1, "units")
        elif event.state & SHIFT_MASK:
            self.canvas.xview_scroll(int(-1 * (event.delta / 120)), "units")
        else:
            self.canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
        return "break"

    def update_position(self, event):
        self._last_motion = (event.x, event.y, getattr(event, "state", 0))
        if self._motion_timer is None:
            self._motion_timer = self.root.after_idle(self.flush_motion)

    def flush_motion(self):
        self._motion_timer = None
        if self._last_motion is None:
            return
        x, y, state = self._last_motion
        ev = SimpleNamespace(x=x, y=y, state=state)
        try:
            self.update_cursor(ev)
        except tk.TclError as error:
            self.cursor_items = []
            self.cursor_id = False
            self.show_cursor_var.set(False)
            if hasattr(self, "status_label"):
                self.status_label.configure(
                    text=f"Cursor overlay disabled (canvas error): {error}"
                )
        if hasattr(self, "position_label"):
            ix, iy = self.canvas_to_image(ev)
            self.last_mouse_image = (ix, iy)
            self.position_label.configure(text=f"X: {ix:4d}  Y: {iy:4d}")

    def apply_performance_settings(self):
        try:
            self.max_display_pixels = max(1, int(self.max_mp_var.get())) * 1_000_000
            self.max_history = max(5, min(100, int(self.history_limit_var.get())))
            _ = max(0, min(50, int(self.frame_delay_var.get())))
        except (ValueError, tk.TclError):
            pass
        while len(self.undo_stack) > self.max_history:
            self.undo_stack.pop(0)
            if self.history_labels:
                self.history_labels.pop(0)
        self.refresh_history()
        self.clamp_current_zoom()
        self.sync_zoom_ui()
        self.rebuild_display()
        self.update_perf_info()

    def update_perf_info(self):
        if not hasattr(self, "perf_info_var"):
            return
        current_mp = (self.workspace_width * self.workspace_height
                      * self.zoom * self.zoom) / 1_000_000
        self.perf_info_var.set(
            f"Budget: {self.max_display_pixels / 1_000_000:.0f} MP | "
            f"Now: {current_mp:.1f} MP | "
            f"Zoom cap: {self.zoom_cap():.2f}x | "
            f"History: {self.max_history}"
        )

    def get_brush_mask(self, size, hardness, shape):
        key = (size, int(hardness), shape)
        cached = self.brush_cache.get(key)
        if cached is not None:
            return cached
        mask = Image.new("L", (size, size), 0)
        draw = ImageDraw.Draw(mask)
        if hardness >= 100:
            if shape == "Square":
                draw.rectangle((0, 0, size - 1, size - 1), fill=255)
            elif shape == "Diamond":
                c = (size - 1) / 2
                draw.polygon([(c, 0), (size - 1, c), (c, size - 1), (0, c)], fill=255)
            else:
                draw.ellipse((0, 0, size - 1, size - 1), fill=255)
        else:
            pixels = mask.load()
            center = (size - 1) / 2
            radius = size / 2
            inner = radius * (hardness / 100.0)
            for y in range(size):
                for x in range(size):
                    dx, dy = x - center, y - center
                    if shape == "Square":
                        dist = max(abs(dx), abs(dy))
                    elif shape == "Diamond":
                        dist = abs(dx) + abs(dy)
                    else:
                        dist = math.hypot(dx, dy)
                    if dist <= inner:
                        pixels[x, y] = 255
                    elif dist < radius:
                        pixels[x, y] = int(255 * (radius - dist) / (radius - inner)) \
                            if radius - inner > 0 else 0
        if len(self.brush_cache) > 80:
            self.brush_cache.clear()
        self.brush_cache[key] = mask
        return mask

    def get_alpha_mask(self, size, hardness, shape, alpha):
        key = (size, int(hardness), shape, int(alpha))
        cached = self._alpha_mask_cache.get(key)
        if cached is not None:
            return cached
        base = self.get_brush_mask(size, hardness, shape)
        scaled = base.point(lambda p, a=alpha: p * a // 255)
        if len(self._alpha_mask_cache) > 120:
            self._alpha_mask_cache.clear()
        self._alpha_mask_cache[key] = scaled
        return scaled

    def blend_rgb(self, base, top, mode):
        if mode == "Multiply":
            return ImageChops.multiply(base, top)
        if mode == "Screen":
            return ImageChops.screen(base, top)
        if mode == "Overlay" and OVERLAY_CHOP is not None:
            return OVERLAY_CHOP(base, top)
        if mode == "Lighten":
            return ImageChops.lighter(base, top)
        if mode == "Darken":
            return ImageChops.darker(base, top)
        if mode == "Difference":
            return ImageChops.difference(base, top)
        return top

    def make_stroke_ctx(self, button):
        size = max(1, int(self.brush_size))
        hardness = 100 if self.current_tool == "Pencil" else int(self.hardness_var.get())
        alpha = max(0, min(255, int(self.alpha_var.get() * self.opacity_var.get() / 100)))
        base = self.secondary_color if button == 3 else self.current_color
        r, g, b, _ = ImageColor.getcolor(base, "RGBA")
        strength = max(1, min(100, int(self.strength_var.get())))
        user_spacing = max(1, int(self.spacing_var.get()))
        eff_spacing = max(1, min(user_spacing, max(1, size // 2)))
        return {
            "size": size, "hardness": hardness, "alpha": alpha,
            "color": (r, g, b, alpha), "mode": self.blend_var.get(),
            "shape": self.brush_shape_var.get(), "symmetry": self.symmetry_var.get(),
            "spacing": eff_spacing,
            "eraser": self.current_tool == "Eraser",
            "clone": self.current_tool == "Clone Stamp",
            "tool": self.current_tool, "strength": strength,
            "button": button,
        }

    def symmetry_points(self, cx, cy, mode):
        cx, cy = int(cx), int(cy)
        mx, my = self.workspace_width - 1 - cx, self.workspace_height - 1 - cy
        points = [(cx, cy)]
        if mode in ("Mirror X", "Both", "Radial 4"):
            points.append((mx, cy))
        if mode in ("Mirror Y", "Both", "Radial 4"):
            points.append((cx, my))
        if mode == "Radial 4":
            points.append((mx, my))
        return points

    def stamp_bounds(self, cx, cy, size):
        left = int(round(cx - size / 2))
        top = int(round(cy - size / 2))
        cl, ct = max(0, left), max(0, top)
        cr = min(self.workspace_width, left + size)
        cb = min(self.workspace_height, top + size)
        if cr <= cl or cb <= ct:
            return None
        return cl, ct, cr, cb, cl - left, ct - top

    def _stamp_geometry(self, cx, cy, ctx):
        size = ctx["size"]
        out = []
        for px, py in self.symmetry_points(cx, cy, ctx["symmetry"]):
            b = self.stamp_bounds(px, py, size)
            if b is None:
                continue
            cl, ct, cr, cb, sub_l, sub_t = b
            out.append((cl, ct, cr, cb, sub_l, sub_t))
        return out

    def apply_brush_stamp(self, cx, cy, ctx):
        if ctx["alpha"] == 0:
            return None
        r, g, b, alpha = ctx["color"]
        layer = self.active_image()
        dirty = None

        if ctx["hardness"] >= 100 and ctx["mode"] == "Normal" \
                and ctx["alpha"] == 255 and not ctx["eraser"]:
            draw = ImageDraw.Draw(layer)
            fill = (r, g, b, alpha)
            size = ctx["size"]
            for px, py in self.symmetry_points(cx, cy, ctx["symmetry"]):
                bounds = self.stamp_bounds(px, py, size)
                if bounds is None:
                    continue
                cl, ct, cr, cb, _l, _t = bounds
                box = (cl, ct, cr, cb)
                if ctx["shape"] == "Square":
                    draw.rectangle(box, fill=fill)
                elif ctx["shape"] == "Diamond":
                    cxm, cym = (cl + cr - 1) / 2.0, (ct + cb - 1) / 2.0
                    draw.polygon([(cxm, ct), (cr - 1, cym), (cxm, cb - 1), (cl, cym)],
                                 fill=fill)
                else:
                    draw.ellipse(box, fill=fill)
                dirty = union_boxes(dirty, (cl, ct, cr, cb))
            return dirty

        alpha_mask_full = self.get_alpha_mask(ctx["size"], ctx["hardness"],
                                             ctx["shape"], alpha)
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            w, h = cr - cl, cb - ct
            scaled_alpha = alpha_mask_full.crop((sub_l, sub_t, sub_l + w, sub_t + h))
            crop = layer.crop((cl, ct, cr, cb))
            if ctx["eraser"]:
                inverse = ImageChops.subtract(Image.new("L", (w, h), 255), scaled_alpha)
                crop.putalpha(ImageChops.multiply(crop.getchannel("A"), inverse))
            else:
                if ctx["mode"] == "Normal":
                    stamp = Image.new("RGBA", (w, h), (r, g, b, 0))
                    stamp.putalpha(scaled_alpha)
                else:
                    top_rgb = Image.new("RGB", (w, h), (r, g, b))
                    blended = self.blend_rgb(crop.convert("RGB"), top_rgb, ctx["mode"])
                    stamp = blended.convert("RGBA")
                    stamp.putalpha(scaled_alpha)
                crop.alpha_composite(stamp)
            layer.paste(crop, (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty

    def fast_stroke_segment(self, x0, y0, x1, y1):
        ctx = self._stroke_ctx
        layer = self.active_image()
        draw = ImageDraw.Draw(layer)
        r, g, b, alpha = ctx["color"]
        fill = (r, g, b, alpha)
        size = ctx["size"]
        half = size / 2.0
        dirty = None
        mode = ctx["symmetry"]
        starts = list(self.symmetry_points(x0, y0, mode))
        ends = list(self.symmetry_points(x1, y1, mode))
        for (sx, sy), (ex, ey) in zip(starts, ends):
            draw.line([(sx, sy), (ex, ey)], fill=fill, width=size)
            draw.ellipse((ex - half, ey - half, ex + half, ey + half), fill=fill)
            draw.ellipse((sx - half, sy - half, sx + half, sy + half), fill=fill)
            dirty = union_boxes(dirty, (
                min(sx, ex) - size, min(sy, ey) - size,
                max(sx, ex) + size + 1, max(sy, ey) + size + 1))
        if dirty:
            x0, y0, x1, y1 = dirty
            dirty = (max(0, x0), max(0, y0),
                     min(self.workspace_width, x1),
                     min(self.workspace_height, y1))
        return dirty

    def apply_clone_stamp(self, cx, cy, ctx):
        if self.clone_sample is None or ctx["alpha"] == 0:
            return None
        layer = self.active_image()
        dirty = None
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            w, h = cr - cl, cb - ct
            mask = self.get_alpha_mask(ctx["size"], ctx["hardness"],
                                       ctx["shape"], ctx["alpha"])
            scaled_alpha = mask.crop((sub_l, sub_t, sub_l + w, sub_t + h))
            src_l, src_t = cl - self.clone_offset[0], ct - self.clone_offset[1]
            sample = Image.new("RGBA", (w, h), (0, 0, 0, 0))
            v_l, v_t = max(0, src_l), max(0, src_t)
            v_r = min(self.workspace_width, src_l + w)
            v_b = min(self.workspace_height, src_t + h)
            if v_r > v_l and v_b > v_t:
                valid = self.clone_sample.crop((v_l, v_t, v_r, v_b))
                sample.paste(valid, (v_l - src_l, v_t - src_t))
            sample.putalpha(ImageChops.multiply(sample.getchannel("A"), scaled_alpha))
            crop = layer.crop((cl, ct, cr, cb))
            crop.alpha_composite(sample)
            layer.paste(crop, (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty

    def apply_smudge_stamp(self, cx, cy, ctx):
        if ctx["alpha"] == 0 or ctx["strength"] == 0:
            return None
        layer = self.active_image()
        previous = ctx.get("smudge_last", (cx, cy))
        dx, dy = int(cx - previous[0]), int(cy - previous[1])
        ctx["smudge_last"] = (cx, cy)
        if dx == 0 and dy == 0:
            return None
        dirty = None
        full_mask = self.get_alpha_mask(ctx["size"], ctx["hardness"],
                                        ctx["shape"], ctx["alpha"])
        if ctx["strength"] < 100:
            strength = int(ctx["strength"])
            full_mask = full_mask.point(lambda p, k=strength: p * k // 100)
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            w, h = cr - cl, cb - ct
            mask = full_mask.crop((sub_l, sub_t, sub_l + w, sub_t + h))
            source = Image.new("RGBA", (w, h), (0, 0, 0, 0))
            sx0, sy0 = max(0, cl - dx), max(0, ct - dy)
            sx1, sy1 = min(self.workspace_width, cr - dx), min(self.workspace_height, cb - dy)
            if sx1 > sx0 and sy1 > sy0:
                sample = layer.crop((sx0, sy0, sx1, sy1))
                source.paste(sample, (sx0 - (cl - dx), sy0 - (ct - dy)))
            target = layer.crop((cl, ct, cr, cb))
            layer.paste(Image.composite(source, target, mask), (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty

    def apply_dodge_burn_stamp(self, cx, cy, ctx, dodge=True):
        if ctx["alpha"] == 0 or ctx["strength"] == 0:
            return None
        layer = self.active_image()
        dirty = None
        full_mask = self.get_brush_mask(ctx["size"], ctx["hardness"], ctx["shape"])
        amount = max(0, min(255, int(ctx["alpha"] * ctx["strength"] / 100)))
        lut = ([255 - ((255 - p) * (255 - p) // 255) for p in range(256)]
               if dodge else [p * p // 255 for p in range(256)])
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            mask = full_mask.crop((sub_l, sub_t, sub_l + cr - cl, sub_t + cb - ct))
            if amount < 255:
                mask = mask.point(lambda p, a=amount: p * a // 255)
            crop = layer.crop((cl, ct, cr, cb))
            r, g, b, alpha = crop.split()
            adjusted = Image.merge("RGBA", (r.point(lut), g.point(lut), b.point(lut), alpha))
            out = Image.composite(adjusted, crop, mask)
            layer.paste(out, (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty

    def apply_blur_stamp(self, cx, cy, ctx):
        if ctx["alpha"] == 0:
            return None
        layer = self.active_image()
        dirty = None
        radius = max(1, min(24, ctx["size"] // 10))
        full_mask = self.get_alpha_mask(ctx["size"], ctx["hardness"],
                                        ctx["shape"], ctx["alpha"])
        pad = radius * 2
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            mask = full_mask.crop((sub_l, sub_t, sub_l + cr - cl, sub_t + cb - ct))
            ex0, ey0 = max(0, cl - pad), max(0, ct - pad)
            ex1, ey1 = min(self.workspace_width, cr + pad), min(self.workspace_height, cb + pad)
            extended = layer.crop((ex0, ey0, ex1, ey1))
            blurred = extended.filter(ImageFilter.GaussianBlur(radius))
            blurred_core = blurred.crop((cl - ex0, ct - ey0, cr - ex0, cb - ey0))
            original = layer.crop((cl, ct, cr, cb))
            layer.paste(Image.composite(blurred_core, original, mask), (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty

    def stamp_at(self, cx, cy, ctx):
        tool = ctx.get("tool", "Brush")
        if ctx.get("clone"):
            return self.apply_clone_stamp(cx, cy, ctx)
        if tool == "Smudge":
            return self.apply_smudge_stamp(cx, cy, ctx)
        if tool == "Dodge":
            return self.apply_dodge_burn_stamp(cx, cy, ctx, True)
        if tool == "Burn":
            return self.apply_dodge_burn_stamp(cx, cy, ctx, False)
        if tool == "Blur":
            return self.apply_blur_stamp(cx, cy, ctx)
        return self.apply_brush_stamp(cx, cy, ctx)

    def stroke_segment(self, x0, y0, x1, y1, ctx, include_start=False):
        dx, dy = x1 - x0, y1 - y0
        distance = max(abs(dx), abs(dy))
        if distance == 0 and not include_start:
            return None
        steps = min(MAX_STAMPS_PER_EVENT, max(1, math.ceil(distance / ctx["spacing"])))
        dirty = None
        for i in range(0 if include_start else 1, steps + 1):
            t = i / steps
            x, y = int(round(x0 + dx * t)), int(round(y0 + dy * t))
            dirty = union_boxes(dirty, self.stamp_at(x, y, ctx))
        return dirty

    def _schedule_stroke(self, x, y):
        if self._pending_stroke is None:
            self._pending_stroke = []
        self._pending_stroke.append((x, y))
        if self._stroke_timer is None:
            try:
                delay = max(0, int(self.frame_delay_var.get()))
            except (ValueError, tk.TclError):
                delay = 16
            if delay == 0:
                self._stroke_timer = self.root.after_idle(self._flush_stroke)
            else:
                self._stroke_timer = self.root.after(delay, self._flush_stroke)

    def _flush_stroke(self):
        self._stroke_timer = None
        if not self._pending_stroke or self._stroke_ctx is None:
            return
        # Drain the complete batch in order. Never replace intermediate
        # mouse/touch coordinates with only the newest event.
        samples = self._pending_stroke
        self._pending_stroke = []
        ctx = self._stroke_ctx
        smoothing = max(0, min(100, int(self.smooth_var.get()))) / 100.0
        dirty = None

        for raw_x, raw_y in samples:
            if smoothing > 0 and self.smooth_x is not None:
                k = 1.0 - 0.85 * smoothing
                x = int(round(self.smooth_x + (raw_x - self.smooth_x) * k))
                y = int(round(self.smooth_y + (raw_y - self.smooth_y) * k))
            else:
                x, y = raw_x, raw_y
            self.smooth_x, self.smooth_y = x, y

            if x == self.last_x and y == self.last_y:
                continue
            if self._fast_line:
                segment_dirty = self.fast_stroke_segment(self.last_x, self.last_y, x, y)
            else:
                segment_dirty = self.stroke_segment(
                    self.last_x, self.last_y, x, y, ctx, include_start=False
                )
            dirty = union_boxes(dirty, segment_dirty)
            self.last_x, self.last_y = x, y

        if dirty:
            self.queue_display_update(dirty)

    def shift_layer_image(self, image, dx, dy):
        dx, dy = int(dx), int(dy)
        out = Image.new("RGBA", image.size, (0, 0, 0, 0))
        out.paste(image, (dx, dy))
        return out

    def translate_box(self, box, dx, dy):
        if not box:
            return None
        x0, y0, x1, y1 = box
        x0 = max(0, x0 + dx)
        y0 = max(0, y0 + dy)
        x1 = min(self.workspace_width, x1 + dx)
        y1 = min(self.workspace_height, y1 + dy)
        if x1 <= x0 or y1 <= y0:
            return None
        return (x0, y0, x1, y1)

    def _compute_selection_shift(self, snapshot, mask, box, dx, dy):
        m = mask.crop(box)
        content = snapshot.crop(box).copy()
        content.putalpha(ImageChops.multiply(content.getchannel("A"), m))

        layer = snapshot.copy()
        inv = ImageChops.subtract(Image.new("L", m.size, 255), m)
        crop = layer.crop(box)
        crop.putalpha(ImageChops.multiply(crop.getchannel("A"), inv))
        layer.paste(crop, box)

        dest = (int(box[0] + dx), int(box[1] + dy))
        overlay = Image.new("RGBA", layer.size, (0, 0, 0, 0))
        sx = max(0, -dest[0]); sy = max(0, -dest[1])
        ox = max(0, dest[0]); oy = max(0, dest[1])
        cw = min(content.width - sx, layer.width - ox)
        ch = min(content.height - sy, layer.height - oy)
        if cw > 0 and ch > 0:
            overlay.alpha_composite(content.crop((sx, sy, sx + cw, sy + ch)), (ox, oy))
        layer.alpha_composite(overlay)

        new_mask = Image.new("L", mask.size, 0)
        new_mask.paste(mask, dest)
        return layer, new_mask

    def apply_move_delta(self, raw_x, raw_y):
        if self.move_start is None:
            return None
        dx = raw_x - self.move_start[0]
        dy = raw_y - self.move_start[1]
        last_dx = self.move_last[0] - self.move_start[0]
        last_dy = self.move_last[1] - self.move_start[1]
        self.move_last = (raw_x, raw_y)
        dirty = None

        if self.move_kind == "layer":
            if dx or dy:
                self.layers[self.active_layer]["image"] = self.shift_layer_image(
                    self.move_layer_base, dx, dy)
                old_box = self.translate_box(self.move_bbox, last_dx, last_dy)
                new_box = self.translate_box(self.move_bbox, dx, dy)
                dirty = union_boxes(old_box, new_box)
                self.move_moved = True
        else:
            if dx or dy:
                layer, mask = self._compute_selection_shift(
                    self.move_layer_base, self.move_mask_base, self.move_box_base, dx, dy)
                self.layers[self.active_layer]["image"] = layer
                self.selection_mask = mask
                box = mask.getbbox()
                self.selection_box = box
                if box is None:
                    self.clear_selection()
                old_box = self.translate_box(self.move_box_base, last_dx, last_dy)
                new_box = self.translate_box(self.move_box_base, dx, dy)
                dirty = union_boxes(old_box, new_box)
                self.move_moved = True
                self.redraw_selection_overlay()

        if dirty:
            x0, y0, x1, y1 = dirty
            dirty = (max(0, x0 - 2), max(0, y0 - 2),
                     min(self.workspace_width, x1 + 2),
                     min(self.workspace_height, y1 + 2))
        return dirty

    def start_move(self, x, y, button):
        self.flush_display_now()
        self.move_start = (x, y)
        self.move_last = (x, y)
        self.move_moved = False
        self.move_before = self.capture_state(light=False)
        self.move_layer_base = self.active_image().copy()
        if self.selection_mask is not None and self.selection_box is not None:
            self.move_kind = "selection"
            self.move_mask_base = self.selection_mask.copy()
            self.move_box_base = self.selection_box
            self.move_bbox = self.selection_box
        else:
            self.move_kind = "layer"
            self.move_mask_base = None
            self.move_box_base = None
            self.move_bbox = self.move_layer_base.getchannel("A").getbbox()
        return "break" if button == 3 else None

    def finish_move(self):
        if self.move_kind is None:
            return
        if self.move_moved and self.move_before is not None:
            desc = "Move Selection" if self.move_kind == "selection" else "Move Layer"
            self.push_state(self.move_before, desc)
        self.move_kind = None
        self.move_before = None
        self.move_layer_base = None
        self.move_mask_base = None
        self.move_box_base = None
        self.move_bbox = None
        self.move_start = None
        self.move_last = None
        self.move_moved = False
        self.redraw_selection_overlay()
        self.update_layer_thumbnail()
        self.flush_display_now()
        self.update_status()

    def cancel_move(self):
        if self.move_kind is None:
            return False
        if self.move_moved:
            self.layers[self.active_layer]["image"] = self.move_layer_base
            if self.move_kind == "selection" and self.move_mask_base is not None:
                self.selection_mask = self.move_mask_base
                self.selection_box = self.move_box_base
            self.queue_display_update((0, 0, self.workspace_width, self.workspace_height))
            self.flush_display_now()
            self.update_layer_thumbnail()
            self.redraw_selection_overlay()
        self.move_kind = None
        self.move_before = None
        self.move_layer_base = None
        self.move_mask_base = None
        self.move_box_base = None
        self.move_bbox = None
        self.move_start = None
        self.move_last = None
        self.move_moved = False
        self.update_status()
        return True

    def nudge_move(self, event, dx, dy):
        if self.typing_focus():
            return "break"
        step = 10 if (getattr(event, "state", 0) & SHIFT_MASK) else 1
        dx *= step
        dy *= step
        if self.selection_mask is not None and self.selection_box is not None:
            self.save_history("Move Selection")
            layer, mask = self._compute_selection_shift(
                self.active_image(), self.selection_mask, self.selection_box, dx, dy)
            self.layers[self.active_layer]["image"] = layer
            self.selection_mask = mask
            box = mask.getbbox()
            if box is None:
                self.clear_selection()
            else:
                self.selection_box = box
                self.redraw_selection_overlay()
        else:
            self.save_history("Move Layer")
            self.layers[self.active_layer]["image"] = self.shift_layer_image(
                self.active_image(), dx, dy)
        self.queue_display_update((0, 0, self.workspace_width, self.workspace_height))
        self.update_layer_thumbnail()
        self.flush_display_now()
        self.update_status()
        return "break"

    def nudge_move_direct(self, dx, dy):
        self.nudge_move(SimpleNamespace(state=0), dx, dy)

    def select_tool(self, tool):
        if tool == "Eyedropper" and self.current_tool != "Eyedropper":
            self.tool_before_picker = self.current_tool
        self.current_tool = tool
        for name, button in self.tool_buttons.items():
            active = name == tool
            button.configure(bg=ACCENT if active else PANEL,
                             activebackground=ACCENT if active else HEADER)
        self.build_tool_options()
        self.update_status()

    def active_image(self):
        return self.layers[self.active_layer]["image"]

    def start_paint(self, event):
        self.flush_display_now()
        button = event.num if event.num in (1, 3) else 1
        self.stroke_button = button
        self.update_cursor(event)
        x, y = self.canvas_to_image(event)
        self.last_mouse_image = (x, y)

        if self.current_tool == "Pan":
            self.canvas.scan_mark(event.x, event.y)
            self.start_x = 0
            return "break"
        if self.current_tool == "Zoom":
            self.set_zoom(self.zoom * (1.25 if button == 1 else 1 / 1.25))
            return "break"
        if self.current_tool == "Move":
            return self.start_move(x, y, button)
        if self.current_tool == "Gradient":
            self.select_start = (x, y)
            self.start_x = x
            self.start_y = y
            return "break" if button == 3 else None

        if self.current_tool in ("Rectangle Select", "Ellipse Select", "Magic Wand", "Lasso"):
            self.canvas.delete("selection_preview")
            self.select_start = (x, y)
            self.selection_in_progress = True
            if self.current_tool == "Magic Wand":
                self.make_magic_wand_selection(x, y)
                self.selection_in_progress = False
                self.select_start = None
            elif self.current_tool == "Lasso":
                self.selection_points = [(x, y)]
            return "break" if button == 3 else None
        if self.current_tool == "Crop":
            self.canvas.delete("selection_preview")
            self.select_start = (x, y)
            self.selection_in_progress = True
            return "break" if button == 3 else None

        if self.current_tool == "Eyedropper":
            r, g, b, _ = self.sample_pixel(x, y)
            self.set_color("#%02X%02X%02X" % (r, g, b),
                           "secondary" if button == 3 else "primary")
            self.select_tool(self.tool_before_picker)
            return "break"

        if self.current_tool == "Clone Stamp":
            if event.state & ALT_MASK:
                self.clone_source = (x, y)
                self.status_label.configure(text=f"Clone source set to X: {x}  Y: {y}")
                return "break"
            if self.clone_source is None:
                messagebox.showinfo("Clone Stamp", "Alt + click to set the source point.")
                return "break"
            self.clone_offset = (x - self.clone_source[0], y - self.clone_source[1])
            self.clone_sample = self.composite_image().copy()

        if self.current_tool == "Text":
            text = simpledialog.askstring("Add Text", "Enter text:")
            if text:
                self.save_history("Add Text")
                layer = self.active_image()
                draw = ImageDraw.Draw(layer)
                font = self.get_text_font()
                draw.text((x, y), text, fill=self.get_draw_color(button=button), font=font)
                try:
                    bbox = draw.textbbox((x, y), text, font=font)
                except Exception:
                    bbox = (x, y, x + 12 * max(1, len(text)), y + 16)
                box = (max(0, int(bbox[0]) - 4), max(0, int(bbox[1]) - 4),
                       min(self.workspace_width, int(bbox[2]) + 4),
                       min(self.workspace_height, int(bbox[3]) + 4))
                self.update_display_region(box)
                self.update_layer_thumbnail()
                self.update_layer_highlight()
            return "break" if button == 3 else None

        if self.current_tool == "Fill Bucket":
            self.save_history("Fill Bucket")
            try:
                ImageDraw.floodfill(self.active_image(), (x, y),
                                    self.get_draw_color(button=button),
                                    thresh=self.tolerance_var.get())
            except Exception:
                self.undo()
                return "break"
            self.rebuild_display()
            self.update_layer_thumbnail()
            self.update_layer_highlight()
            return "break" if button == 3 else None

        stroke_tools = STAMP_TOOLS + SHAPE_TOOLS
        if self.current_tool not in stroke_tools:
            return "break" if button == 3 else None

        old = self.active_image()
        self.snapshot = old
        self.snapshot_layer = self.active_layer
        self.layers[self.active_layer]["image"] = old.copy()

        self.start_x = self.last_x = x
        self.start_y = self.last_y = y
        self.smooth_x = self.smooth_y = None
        # Keep every pointer sample; coalescing to the latest point caused
        # long straight chords and visibly incorrect corners.
        self._pending_stroke = []
        self._stroke_ctx = self.make_stroke_ctx(button)

        ctx = self._stroke_ctx
        self._fast_line = (ctx["hardness"] >= 100 and ctx["mode"] == "Normal"
                           and ctx["alpha"] == 255 and not ctx["eraser"]
                           and not ctx["clone"] and ctx["shape"] == "Round")

        if self.current_tool in STAMP_TOOLS:
            dirty = self.stamp_at(x, y, ctx)
            if dirty:
                self.queue_display_update(dirty)
        return "break" if button == 3 else None

    def paint(self, event):
        self.update_cursor(event)
        if self.current_tool == "Pan":
            if self.start_x is not None:
                self.canvas.scan_dragto(event.x, event.y, gain=1)
            return "break"
        raw_x, raw_y = self.canvas_to_image(event)
        self.last_mouse_image = (raw_x, raw_y)
        if self.selection_in_progress and self.select_start is not None:
            self.update_selection_preview(raw_x, raw_y)
            return "break"
        if self.current_tool == "Move" and self.move_kind is not None:
            dirty = self.apply_move_delta(raw_x, raw_y)
            if dirty:
                self.queue_display_update(dirty)
            return "break"
        if self.current_tool == "Gradient" and self.select_start is not None:
            self.canvas.delete("selection_preview")
            sx, sy = self.select_start
            self.canvas.create_line(sx * self.zoom, sy * self.zoom,
                                    raw_x * self.zoom, raw_y * self.zoom,
                                    fill=ACCENT, width=1, dash=(3, 3),
                                    tags=("selection_preview",))
            self.raise_overlays()
            return "break"
        if self.start_x is None or self._stroke_ctx is None:
            return "break"

        if self.current_tool in STAMP_TOOLS:
            self._schedule_stroke(raw_x, raw_y)
        elif self.current_tool in SHAPE_TOOLS:
            self.draw_shape_preview(raw_x, raw_y, bool(event.state & SHIFT_MASK))
        return "break"

    def stop_paint(self, event):
        if self._stroke_timer is not None:
            try:
                self.root.after_cancel(self._stroke_timer)
            except tk.TclError:
                pass
            self._stroke_timer = None
            self._flush_stroke()
        self._pending_stroke = None
        self.flush_display_now()

        if self.current_tool == "Pan":
            self.start_x = None
            return "break"
        x, y = self.canvas_to_image(event)
        self.last_mouse_image = (x, y)
        if self.selection_in_progress and self.select_start is not None:
            self.finish_selection(x, y)
            return "break"
        if self.current_tool == "Move" and self.move_kind is not None:
            self.finish_move()
            return "break"
        if self.current_tool == "Gradient" and self.select_start is not None:
            self.apply_gradient(self.select_start[0], self.select_start[1], x, y)
            self.canvas.delete("selection_preview")
            self.select_start = None
            self.start_x = self.start_y = None
            return "break"
        if self.start_x is None:
            return "break"

        brush_like = self.current_tool in STAMP_TOOLS
        shape_like = self.current_tool in SHAPE_TOOLS

        if brush_like:
            self.save_history_from_snapshot(self.current_tool)
            self.update_layer_thumbnail()
            self.update_layer_highlight()
        elif shape_like:
            self.save_history_from_snapshot(self.current_tool)
            if self.preview_id:
                self.canvas.delete(self.preview_id)
                self.preview_id = None
            shift_down = bool(event.state & SHIFT_MASK)
            draw = ImageDraw.Draw(self.active_image())
            color = self.get_draw_color()
            ex, ey = x, y
            if shift_down:
                dx = x - self.start_x
                dy = y - self.start_y
                m = max(abs(dx), abs(dy))
                ex = self.start_x + (1 if dx >= 0 else -1) * m
                ey = self.start_y + (1 if dy >= 0 else -1) * m
            if self.current_tool == "Line":
                draw.line((self.start_x, self.start_y, ex, ey),
                          fill=color, width=self.brush_size)
                dirty = (min(self.start_x, ex) - self.brush_size,
                         min(self.start_y, ey) - self.brush_size,
                         max(self.start_x, ex) + self.brush_size + 1,
                         max(self.start_y, ey) + self.brush_size + 1)
            else:
                left, top = min(self.start_x, ex), min(self.start_y, ey)
                right, bottom = max(self.start_x, ex) + 1, max(self.start_y, ey) + 1
                box = (left, top, right, bottom)
                if self.fill_var.get() == "Filled":
                    (draw.rectangle if self.current_tool == "Rectangle" else draw.ellipse)(box, fill=color)
                else:
                    (draw.rectangle if self.current_tool == "Rectangle" else draw.ellipse)(
                        box, outline=color, width=self.brush_size)
                dirty = (left - self.brush_size, top - self.brush_size,
                         right + self.brush_size, bottom + self.brush_size)
            self.update_display_region(dirty)
            self.update_layer_thumbnail()
            self.update_layer_highlight()

        self.snapshot = None
        self.start_x = self.start_y = None
        self.last_x = self.last_y = None
        self.smooth_x = self.smooth_y = None
        self._stroke_ctx = None
        self._fast_line = False
        self.raise_overlays()
        self.update_status()
        return "break"

    def draw_shape_preview(self, x, y, constrained=False):
        if self.preview_id:
            self.canvas.delete(self.preview_id)
            self.preview_id = None
        ex, ey = x, y
        if constrained:
            dx = x - self.start_x
            dy = y - self.start_y
            m = max(abs(dx), abs(dy))
            ex = self.start_x + (1 if dx >= 0 else -1) * m
            ey = self.start_y + (1 if dy >= 0 else -1) * m
        coords = [v * self.zoom for v in (self.start_x, self.start_y, ex, ey)]
        width = max(1, int(self.brush_size * self.zoom))
        color = self.secondary_color if self.stroke_button == 3 else self.current_color
        if self.current_tool == "Line":
            self.preview_id = self.canvas.create_line(*coords, fill=color, width=width)
        elif self.current_tool == "Rectangle":
            self.preview_id = self.canvas.create_rectangle(*coords, outline=color, width=width)
        else:
            self.preview_id = self.canvas.create_oval(*coords, outline=color, width=width)
        self.raise_overlays()

    def apply_gradient(self, x0, y0, x1, y1):
        self.save_history("Gradient")
        try:
            gtype = self.gradient_type_var.get()
            if gtype == "Radial":
                grad = ImageDraw.radial_gradient("L")
            else:
                grad = ImageDraw.linear_gradient("L")
                dx = x1 - x0
                dy = y1 - y0
                if dx or dy:
                    angle = math.degrees(math.atan2(-dy, dx))
                    grad = grad.rotate(-angle, resample=RESAMPLE_BILINEAR, expand=True)
            size = (self.workspace_width, self.workspace_height)
            grad = grad.resize(size, RESAMPLE_BILINEAR)
            colored = ImageOps.colorize(grad, black=self.secondary_color,
                                        white=self.current_color).convert("RGBA")
            layer = self.active_image()
            mask = self.selection_mask if self.selection_mask is not None else None
            layer.paste(colored, (0, 0), mask)
        except Exception:
            pass
        self.rebuild_display()
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()

    def update_selection_preview(self, x, y):
        self.canvas.delete("selection_preview")
        if self.current_tool == "Lasso" and self.selection_points is not None:
            last = self.selection_points[-1]
            if x != last[0] or y != last[1]:
                self.selection_points.append((x, y))
            if len(self.selection_points) >= 2:
                coords = []
                for px, py in self.selection_points:
                    coords.extend((px * self.zoom, py * self.zoom))
                self.canvas.create_line(*coords, fill="#ffffff", width=1,
                                        dash=(4, 4), tags=("selection_preview",))
            return
        if self.select_start is None:
            return
        sx, sy = self.select_start
        args = dict(tags=("selection_preview",), width=1, dash=(4, 4), outline="#ffffff")
        if self.current_tool == "Rectangle Select":
            self.canvas.create_rectangle(sx * self.zoom, sy * self.zoom,
                                         x * self.zoom, y * self.zoom, **args)
        elif self.current_tool == "Ellipse Select":
            self.canvas.create_oval(sx * self.zoom, sy * self.zoom,
                                    x * self.zoom, y * self.zoom, **args)
        elif self.current_tool == "Crop":
            self.canvas.create_rectangle(sx * self.zoom, sy * self.zoom,
                                         x * self.zoom, y * self.zoom,
                                         outline="#00ff88", width=2, dash=(6, 4),
                                         tags=("selection_preview",))
        self.raise_overlays()

    def build_selection_mask(self, shape, box=None, points=None):
        w, h = self.workspace_width, self.workspace_height
        scale = 2 if self.antialias_var.get() else 1
        if w * h * scale * scale > 8_000_000:
            scale = 1
        mask = Image.new("L", (w * scale, h * scale), 0)
        draw = ImageDraw.Draw(mask)
        if shape == "Ellipse Select" and box:
            draw.ellipse(tuple(int(v * scale) for v in box), fill=255)
        elif shape == "Lasso" and points:
            draw.polygon([(int(px * scale), int(py * scale)) for px, py in points], fill=255)
        elif box:
            draw.rectangle(tuple(int(v * scale) for v in box), fill=255)
        if scale > 1:
            mask = mask.resize((w, h), RESAMPLE_BOX)
        return mask

    def set_selection_mask(self, mask, shape, points=None, fallback=None, feather=True):
        if feather and self.feather_var.get() > 0:
            radius = max(0, min(40, int(self.feather_var.get())))
            if radius:
                mask = mask.filter(ImageFilter.GaussianBlur(radius))
        bbox = mask.getbbox()
        if bbox is None and fallback:
            fx = max(0, min(self.workspace_width - 1, int(fallback[0])))
            fy = max(0, min(self.workspace_height - 1, int(fallback[1])))
            mask.putpixel((fx, fy), 255)
            bbox = mask.getbbox()
        if bbox is None:
            self.clear_selection()
            return
        self.selection_mask = mask
        self.selection_box = bbox
        self.selection_shape = shape
        self.selection_points = points
        self.selection_in_progress = False
        self.select_start = None
        self.redraw_selection_overlay()
        self.update_status()

    def finish_selection(self, x, y):
        self.canvas.delete("selection_preview")
        if self.current_tool == "Crop":
            self.crop_canvas(x, y)
            self.selection_in_progress = False
            self.select_start = None
            return
        sx, sy = self.select_start
        box = (min(sx, x), min(sy, y), max(sx, x) + 1, max(sy, y) + 1)
        if self.current_tool == "Rectangle Select":
            self.set_selection_mask(self.build_selection_mask("Rectangle Select", box=box),
                                    "Rectangle Select", None, (sx, sy))
        elif self.current_tool == "Ellipse Select":
            self.set_selection_mask(self.build_selection_mask("Ellipse Select", box=box),
                                    "Ellipse Select", None, (sx, sy))
        elif self.current_tool == "Lasso":
            pts = list(self.selection_points or [])
            if pts and pts[-1] != (x, y):
                pts.append((x, y))
            if len(pts) >= 3:
                self.set_selection_mask(self.build_selection_mask("Lasso", points=pts),
                                        "Lasso", pts, (sx, sy))
            else:
                self.set_selection_mask(self.build_selection_mask("Rectangle Select", box=box),
                                        "Rectangle Select", None, (sx, sy))

    def marker_present(self, source, marker):
        diff = ImageChops.difference(source, Image.new("RGB", source.size, marker))
        r, g, b = diff.split()
        return ImageChops.darker(ImageChops.darker(r, g), b).getextrema()[0] == 0

    def make_magic_wand_selection(self, x, y):
        source = self.composite_image().convert("RGB")
        marker = (0, 255, 0)
        for _ in range(48):
            if not self.marker_present(source, marker):
                break
            marker = (random.randrange(256), random.randrange(256), random.randrange(256))
        working = source.copy()
        try:
            ImageDraw.floodfill(working, (x, y), marker, thresh=self.tolerance_var.get())
        except Exception:
            return
        diff = ImageChops.difference(source, working)
        r, g, b = diff.split()
        changed = ImageChops.lighter(ImageChops.lighter(r, g), b)
        mask = changed.point(lambda v: 255 if v else 0)
        mask.putpixel((x, y), 255)
        self.set_selection_mask(mask, "Magic Wand", None, (x, y))

    def clear_selection(self):
        self.selection_mask = None
        self.selection_box = None
        self.selection_points = None
        self.selection_shape = None
        self.selection_in_progress = False
        self.select_start = None
        if hasattr(self, "canvas"):
            self.canvas.delete("selection_preview")
            self.redraw_selection_overlay()
        self.update_status()

    def select_all(self):
        mask = Image.new("L", (self.workspace_width, self.workspace_height), 255)
        self.set_selection_mask(mask, "Rectangle Select", None, feather=False)

    def modify_selection(self, kind):
        if self.selection_mask is None:
            messagebox.showinfo("Selection", "Create a selection first.")
            return
        mask = self.selection_mask
        if kind == "Expand":
            mask = mask.filter(ImageFilter.MaxFilter(5))
        elif kind == "Shrink":
            mask = mask.filter(ImageFilter.MinFilter(5))
        elif kind == "Invert":
            mask = ImageOps.invert(mask)
        elif kind == "Feather":
            radius = max(0, min(40, int(self.feather_var.get())))
            mask = mask.filter(ImageFilter.GaussianBlur(radius)) if radius else mask
        else:
            return
        self.set_selection_mask(mask, self.selection_shape or "Rectangle Select",
                                None, feather=False)

    def copy_selection(self):
        base = self.composite_image() if self.copy_merged_var.get() else self.active_image()
        if self.selection_mask is not None and self.selection_box:
            box = self.selection_box
            crop = base.crop(box)
            mask = self.selection_mask.crop(box)
            crop.putalpha(ImageChops.multiply(crop.getchannel("A"), mask))
            self.clipboard = {"image": crop, "box": box}
        else:
            self.clipboard = {"image": base.copy(),
                              "box": (0, 0, self.workspace_width, self.workspace_height)}

    def cut_selection(self):
        self.copy_selection()
        if not self.clipboard:
            return
        self.save_history("Cut")
        box = self.clipboard["box"]
        layer = self.active_image()
        if self.selection_mask is not None:
            mask = self.selection_mask.crop(box)
            inverse = ImageChops.subtract(Image.new("L", mask.size, 255), mask)
            crop = layer.crop(box)
            crop.putalpha(ImageChops.multiply(crop.getchannel("A"), inverse))
            layer.paste(crop, box)
            self.update_display_region(box)
        else:
            layer.paste(Image.new("RGBA", layer.size, (0, 0, 0, 0)), (0, 0))
            self.rebuild_display()
        self.update_layer_thumbnail()
        self.update_layer_highlight()

    def composite_at(self, target, source, dest):
        x, y = int(dest[0]), int(dest[1])
        w, h = target.size
        if 0 <= x and 0 <= y and x + source.width <= w and y + source.height <= h:
            target.alpha_composite(source, (x, y))
            return (x, y, x + source.width, y + source.height)
        overlay = Image.new("RGBA", target.size, (0, 0, 0, 0))
        sx, sy = max(0, -x), max(0, -y)
        dx, dy = max(0, x), max(0, y)
        cw = min(source.width - sx, w - dx)
        ch = min(source.height - sy, h - dy)
        if cw <= 0 or ch <= 0:
            return None
        overlay.alpha_composite(source.crop((sx, sy, sx + cw, sy + ch)), (dx, dy))
        target.alpha_composite(overlay)
        return (dx, dy, dx + cw, dy + ch)

    def paste_selection(self):
        if not self.clipboard:
            return
        box = self.clipboard["box"]
        source = self.clipboard["image"]
        if self.paste_at_cursor_var.get():
            cx, cy = self.last_mouse_image
            dest = (cx - source.width // 2, cy - source.height // 2)
        else:
            dest = (box[0], box[1])
        if self.paste_new_layer_var.get():
            self.save_history("Paste as New Layer", detach=False)
            new_image = Image.new("RGBA", (self.workspace_width, self.workspace_height),
                                  (0, 0, 0, 0))
            dirty = self.composite_at(new_image, source, dest)
            self.layers.append(self.layer_dict("Pasted Layer", new_image))
            self.active_layer = len(self.layers) - 1
            self.refresh_layers()
        else:
            self.save_history("Paste")
            dirty = self.composite_at(self.active_image(), source, dest)
            if dirty:
                self.update_display_region(dirty)
            self.update_layer_thumbnail()
            self.update_layer_highlight()
        self.update_status()

    def delete_selection(self):
        if self.selection_mask is None:
            self.clear_active_layer()
            return
        self.save_history("Clear Selection")
        box = self.selection_box
        mask = self.selection_mask.crop(box)
        inverse = ImageChops.subtract(Image.new("L", mask.size, 255), mask)
        layer = self.active_image()
        crop = layer.crop(box)
        crop.putalpha(ImageChops.multiply(crop.getchannel("A"), inverse))
        layer.paste(crop, box)
        self.update_display_region(box)
        self.update_layer_thumbnail()
        self.update_layer_highlight()

    def crop_canvas(self, x, y):
        if self.select_start is None:
            return
        sx, sy = self.select_start
        left, top = max(0, min(sx, x)), max(0, min(sy, y))
        right = min(self.workspace_width, max(sx, x) + 1)
        bottom = min(self.workspace_height, max(sy, y) + 1)
        if right <= left or bottom <= top:
            return
        self.save_history("Crop Canvas", detach=False)
        new_layers = []
        for layer in self.layers:
            cropped = layer["image"].crop((left, top, right, bottom))
            new_layers.append(self.layer_dict(layer["name"], cropped,
                                              layer["visible"],
                                              layer.get("opacity", 255),
                                              layer.get("mode", "Normal")))
        self.layers = new_layers
        self.workspace_width, self.workspace_height = right - left, bottom - top
        self.width_var.set(str(self.workspace_width))
        self.height_var.set(str(self.workspace_height))
        self.clear_selection()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def abort_stroke(self):
        aborted = False
        if self.start_x is not None and self.snapshot is not None:
            idx = self.snapshot_layer
            if 0 <= idx < len(self.layers):
                self.layers[idx]["image"] = self.snapshot.copy()
                aborted = True
        if self._stroke_timer is not None:
            try:
                self.root.after_cancel(self._stroke_timer)
            except tk.TclError:
                pass
            self._stroke_timer = None
        self._pending_stroke = None
        self.snapshot = None
        self.start_x = self.start_y = None
        self.last_x = self.last_y = None
        self.smooth_x = self.smooth_y = None
        self._stroke_ctx = None
        self._fast_line = False
        if self.preview_id:
            self.canvas.delete(self.preview_id)
            self.preview_id = None
        return aborted

    def cancel_shape(self, event=None):
        if self.cancel_move():
            return "break"
        if self.selection_in_progress:
            self.canvas.delete("selection_preview")
            self.selection_in_progress = False
            self.select_start = None
            self.selection_points = None
            return "break"
        if self.current_tool == "Gradient" and self.select_start is not None:
            self.canvas.delete("selection_preview")
            self.select_start = None
            self.start_x = self.start_y = None
            return "break"
        if self.abort_stroke():
            self.cancel_pending_display()
            self.rebuild_display()
            return "break"
        if self.selection_mask is not None:
            self.clear_selection()
            return "break"
        return "break"

    def capture_state(self, light=False):
        return {
            "layers": [
                {"name": l["name"],
                 "image": l["image"] if light else l["image"].copy(),
                 "visible": l["visible"],
                 "opacity": l.get("opacity", 255),
                 "mode": l.get("mode", "Normal")}
                for l in self.layers
            ],
            "active": self.active_layer,
            "width": self.workspace_width,
            "height": self.workspace_height,
        }

    def push_state(self, state, description):
        self.undo_stack.append(state)
        self.history_labels.append(description)
        while len(self.undo_stack) > self.max_history:
            self.undo_stack.pop(0)
            if self.history_labels:
                self.history_labels.pop(0)
        self.redo_stack.clear()
        self.redo_labels.clear()
        self.refresh_history()

    def save_history(self, description="Action", detach=True):
        state = self.capture_state(light=True)
        self.push_state(state, description)
        if detach:
            self.cow_all()

    def save_history_from_snapshot(self, description="Draw"):
        if self.snapshot is None:
            return
        state = self.capture_state(light=False)
        idx = self.snapshot_layer
        if 0 <= idx < len(state["layers"]):
            state["layers"][idx]["image"] = self.snapshot
        self.push_state(state, description)

    def restore_state(self, state):
        self.layers = [
            {"name": l["name"], "image": l["image"].copy(),
             "visible": l["visible"], "opacity": l.get("opacity", 255),
             "mode": l.get("mode", "Normal")}
            for l in state["layers"]
        ]
        self.active_layer = min(state["active"], len(self.layers) - 1)
        self.workspace_width = state["width"]
        self.workspace_height = state["height"]
        self.width_var.set(str(self.workspace_width))
        self.height_var.set(str(self.workspace_height))
        self.clear_selection()
        self.refresh_layers()
        self.sync_layer_opacity_ui()
        self.rebuild_display()
        self.update_status()

    def undo(self):
        self.abort_stroke()
        self.cancel_pending_display()
        if not self.undo_stack:
            return
        self.redo_stack.append(self.capture_state(light=False))
        self.redo_labels.append(self.history_labels.pop() if self.history_labels else "Action")
        self.restore_state(self.undo_stack.pop())
        self.refresh_history()

    def redo(self):
        self.abort_stroke()
        self.cancel_pending_display()
        if not self.redo_stack:
            return
        self.undo_stack.append(self.capture_state(light=False))
        self.history_labels.append(self.redo_labels.pop() if self.redo_labels else "Action")
        self.restore_state(self.redo_stack.pop())
        self.refresh_history()

    def refresh_history(self):
        if not hasattr(self, "history_list"):
            return
        self.history_list.delete(0, "end")
        for label in self.history_labels:
            self.history_list.insert("end", "• " + label)
        if self.history_labels:
            self.history_list.selection_clear(0, "end")
            self.history_list.selection_set("end")
            self.history_list.see("end")

    def make_thumbnail(self, image):
        key = (id(image), image.size)
        hit = self.thumb_cache.get(key)
        if hit is not None:
            return hit[1]
        w, h = image.size
        factor = max(1, min(w // 64, h // 64, 8))
        if factor > 1:
            try:
                small = image.reduce(factor)
            except Exception:
                small = image.resize((max(1, w // factor), max(1, h // factor)), RESAMPLE_BOX)
        else:
            small = image
        thumb = small.copy()
        thumb.thumbnail((28, 28), RESAMPLE_BOX)
        checker = Image.new("RGBA", (32, 32), (255, 255, 255, 255))
        d = ImageDraw.Draw(checker)
        for ty in range(0, 32, 8):
            for tx in range(0, 32, 8):
                if (tx // 8 + ty // 8) % 2 == 0:
                    d.rectangle((tx, ty, tx + 7, ty + 7), fill=(220, 220, 220, 255))
        checker.paste(thumb, ((32 - thumb.width) // 2, (32 - thumb.height) // 2), thumb)
        photo = ImageTk.PhotoImage(checker)
        if len(self.thumb_cache) > 80:
            self.thumb_cache.clear()
        self.thumb_cache[key] = (image, photo)
        return photo

    def update_layer_thumbnail(self, index=None):
        if index is None:
            index = self.active_layer
        if not (0 <= index < len(self.layers)):
            return
        row = self.layer_rows.get(index)
        if not row:
            return
        try:
            photo = self.make_thumbnail(self.layers[index]["image"])
        except Exception:
            return
        self.layer_thumbnails.append(photo)
        row[2].configure(image=photo)

    def refresh_layers(self):
        if not hasattr(self, "layer_list_frame"):
            return
        self.thumb_cache.clear()
        for widget in self.layer_list_frame.winfo_children():
            widget.destroy()
        self.layer_thumbnails.clear()
        self.layer_rows.clear()

        for index in reversed(range(len(self.layers))):
            layer = self.layers[index]
            is_active = index == self.active_layer
            background = ACCENT if is_active else PANEL
            foreground = "#ffffff" if is_active else TEXT
            frame = tk.Frame(self.layer_list_frame, bg=background)
            frame.pack(fill="x", pady=1, padx=2)

            def select_layer(event, idx=index):
                self.root.after_idle(lambda: self.on_layer_select(idx))

            def toggle_visibility(event, idx=index):
                self.root.after_idle(lambda: self.toggle_layer_visibility(idx))
                return "break"

            def on_row_enter(e, f=frame):
                if f["bg"] == PANEL:
                    f.configure(bg=HOVER)
            def on_row_leave(e, f=frame, active=is_active):
                if f["bg"] == HOVER:
                    f.configure(bg=ACCENT if active else PANEL)

            frame.bind("<Button-1>", select_layer)
            frame.bind("<Enter>", on_row_enter)
            frame.bind("<Leave>", on_row_leave)
            vis = tk.Label(frame, text="👁" if layer["visible"] else "🚫",
                           bg=background, fg=foreground, font=("Segoe UI", 10))
            vis.pack(side="left", padx=(5, 2))
            vis.bind("<Button-1>", toggle_visibility)
            photo = self.make_thumbnail(layer["image"])
            self.layer_thumbnails.append(photo)
            thumb = tk.Label(frame, image=photo, bg=background, fg=foreground)
            thumb.pack(side="left", padx=2)
            thumb.bind("<Button-1>", select_layer)
            name = tk.Label(frame, text=self.layer_display_name(layer),
                            bg=background, fg=foreground, font=("Segoe UI", 9))
            name.pack(side="left", padx=4)
            name.bind("<Button-1>", select_layer)
            name.bind("<Double-Button-1>", lambda e: self.rename_layer())
            self.layer_rows[index] = (frame, vis, thumb, name)
            if hasattr(self, "right_scroll"):
                self.right_scroll.bind_widget(frame)
        self.sync_layer_opacity_ui()

    def layer_display_name(self, layer):
        op = int(layer.get("opacity", 255))
        mode = layer.get("mode", "Normal")
        text = layer["name"]
        if mode != "Normal":
            text += f" [{mode}]"
        if op < 255:
            text += f" ({round(op * 100 / 255)}%)"
        return text

    def update_layer_highlight(self):
        for idx, row in self.layer_rows.items():
            if not (0 <= idx < len(self.layers)):
                continue
            frame, vis, thumb, name = row
            is_active = idx == self.active_layer
            bg = ACCENT if is_active else PANEL
            fg = "#ffffff" if is_active else TEXT
            frame.configure(bg=bg)
            for widget in (vis, thumb, name):
                widget.configure(bg=bg, fg=fg)
            vis.configure(text="👁" if self.layers[idx]["visible"] else "🚫")
            name.configure(text=self.layer_display_name(self.layers[idx]))
        self.raise_overlays()

    def on_layer_select(self, index):
        if not (0 <= index < len(self.layers)) or index == self.active_layer:
            return
        self.active_layer = index
        self.update_layer_highlight()
        self.sync_layer_opacity_ui()
        self.update_status()

    def sync_layer_opacity_ui(self):
        if not self.layers:
            return
        op = int(self.layers[self.active_layer].get("opacity", 255))
        pct = round(op * 100 / 255)
        self._opacity_busy = True
        try:
            self.layer_opacity_var.set(pct)
        finally:
            self._opacity_busy = False
        self.layer_opacity_label_var.set(f"{pct}%")
        self.layer_mode_var.set(self.layers[self.active_layer].get("mode", "Normal"))
        self._opacity_before = None

    def preview_layer_opacity(self, value):
        if self._opacity_busy or not self.layers:
            return
        try:
            pct = max(0, min(100, int(float(value))))
        except (TypeError, ValueError, tk.TclError):
            return
        op = round(pct * 255 / 100)
        layer = self.layers[self.active_layer]
        if self._opacity_before is None:
            self._opacity_before = int(layer.get("opacity", 255))
        if int(layer.get("opacity", 255)) == op:
            return
        layer["opacity"] = op
        self.layer_opacity_label_var.set(f"{pct}%")
        self.queue_display_update((0, 0, self.workspace_width, self.workspace_height))
        row = self.layer_rows.get(self.active_layer)
        if row:
            row[3].configure(text=self.layer_display_name(layer))

    def commit_layer_opacity(self, event=None):
        if self._opacity_busy or self._opacity_before is None:
            return "break"
        before = self._opacity_before
        self._opacity_before = None
        current = int(self.layers[self.active_layer].get("opacity", 255))
        if current == before:
            return "break"
        state = self.capture_state(light=True)
        state["layers"][self.active_layer]["opacity"] = before
        self.push_state(state, "Layer Opacity")
        self.cow_all()
        self.flush_display_now()
        self.update_layer_highlight()
        self.update_status()
        return "break"

    def set_layer_mode(self, mode):
        if mode not in BLEND_MODES:
            return
        layer = self.layers[self.active_layer]
        if layer.get("mode", "Normal") == mode:
            return
        self.save_history("Layer Mode")
        layer["mode"] = mode
        self.rebuild_display()
        self.update_layer_highlight()
        self.update_status()

    def flip_active_layer(self, direction):
        self.save_history("Flip Layer")
        image = self.active_image()
        if direction == "H":
            image = image.transpose(TRANS.FLIP_LEFT_RIGHT)
        else:
            image = image.transpose(TRANS.FLIP_TOP_BOTTOM)
        self.layers[self.active_layer]["image"] = image
        self.rebuild_display()
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()

    def add_layer(self):
        self.save_history("Add Layer")
        self.layers.append(self.make_layer(f"Layer {len(self.layers)}"))
        self.active_layer = len(self.layers) - 1
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def duplicate_layer(self):
        self.save_history("Duplicate Layer")
        source = self.layers[self.active_layer]
        self.layers.append(self.layer_dict(source["name"] + " copy",
                                           source["image"].copy(),
                                           source["visible"],
                                           source.get("opacity", 255),
                                           source.get("mode", "Normal")))
        self.active_layer = len(self.layers) - 1
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def rename_layer(self):
        name = simpledialog.askstring("Rename Layer", "Layer name:",
                                      initialvalue=self.layers[self.active_layer]["name"])
        if name and name.strip():
            self.save_history("Rename Layer")
            self.layers[self.active_layer]["name"] = name.strip()
            self.refresh_layers()
            self.update_status()

    def delete_layer(self):
        if len(self.layers) <= 1:
            messagebox.showinfo("Layers", "At least one layer must remain.")
            return
        self.save_history("Delete Layer")
        del self.layers[self.active_layer]
        self.active_layer = min(self.active_layer, len(self.layers) - 1)
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def move_layer_up(self):
        if self.active_layer >= len(self.layers) - 1:
            return
        self.save_history("Move Layer")
        i = self.active_layer
        self.layers[i], self.layers[i + 1] = self.layers[i + 1], self.layers[i]
        self.active_layer += 1
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def move_layer_down(self):
        if self.active_layer <= 0:
            return
        self.save_history("Move Layer")
        i = self.active_layer
        self.layers[i], self.layers[i - 1] = self.layers[i - 1], self.layers[i]
        self.active_layer -= 1
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def toggle_layer_visibility(self, index=None):
        if index is None:
            index = self.active_layer
        if not (0 <= index < len(self.layers)):
            return
        self.save_history("Toggle Visibility")
        self.layers[index]["visible"] = not self.layers[index]["visible"]
        self.active_layer = index
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def merge_visible_layers(self):
        visible = [i for i, layer in enumerate(self.layers) if layer["visible"]]
        if len(visible) < 2:
            return
        self.save_history("Merge Visible")
        merged = Image.new("RGBA", (self.workspace_width, self.workspace_height),
                           (0, 0, 0, 0))
        for i in visible:
            layer = self.layers[i]
            self._compose_layer_over(merged, self.layer_for_composite(layer),
                                     int(layer.get("opacity", 255)),
                                     layer.get("mode", "Normal"))
        visible_set = set(visible)
        top_index = visible[-1]
        rebuilt = []
        merged_index = 0
        for i, layer in enumerate(self.layers):
            if i in visible_set:
                if i == top_index:
                    merged_index = len(rebuilt)
                    rebuilt.append(self.layer_dict("Merged Layer", merged, True, 255))
                continue
            rebuilt.append(layer)
        self.layers = rebuilt
        self.active_layer = merged_index
        self.composite_cache.clear()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def clear_active_layer(self):
        if self.selection_mask is not None:
            self.delete_selection()
            return
        self.save_history("Clear Layer")
        self.layers[self.active_layer]["image"] = Image.new(
            "RGBA", (self.workspace_width, self.workspace_height), (0, 0, 0, 0))
        self.composite_cache.clear()
        self.rebuild_display()
        self.update_layer_thumbnail()
        self.update_layer_highlight()

    def flatten_all(self):
        self.save_history("Flatten All")
        merged = self.composite_image()
        self.layers = [self.layer_dict("Flattened", merged, True, 255)]
        self.active_layer = 0
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def resize_workspace(self):
        try:
            width, height = int(self.width_var.get()), int(self.height_var.get())
            if not (1 <= width <= 5000 and 1 <= height <= 5000):
                raise ValueError
        except (ValueError, tk.TclError):
            messagebox.showerror("Invalid Input",
                                 "Workspace dimensions must be between 1 and 5000 pixels.")
            return
        self.save_history("Resize Canvas")
        offset = ((width - self.workspace_width) // 2,
                  (height - self.workspace_height) // 2)
        new_layers = []
        for layer in self.layers:
            canvas = Image.new("RGBA", (width, height), (0, 0, 0, 0))
            canvas.paste(layer["image"], offset)
            new_layers.append(self.layer_dict(layer["name"], canvas,
                                              layer["visible"],
                                              layer.get("opacity", 255),
                                              layer.get("mode", "Normal")))
        self.layers = new_layers
        self.workspace_width, self.workspace_height = width, height
        self.composite_cache.clear()
        self.clear_selection()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def scale_image(self):
        try:
            width = simpledialog.askinteger("Scale Image", "New width (px):",
                                            initialvalue=self.workspace_width,
                                            minvalue=1, maxvalue=8000)
            if width is None:
                return
            height = simpledialog.askinteger("Scale Image", "New height (px):",
                                             initialvalue=self.workspace_height,
                                             minvalue=1, maxvalue=8000)
            if height is None:
                return
        except Exception:
            return
        self.save_history("Scale Image")
        new_layers = []
        for layer in self.layers:
            img = layer["image"].resize((width, height), RESAMPLE_LANCZOS)
            new_layers.append(self.layer_dict(layer["name"], img,
                                              layer["visible"],
                                              layer.get("opacity", 255),
                                              layer.get("mode", "Normal")))
        self.layers = new_layers
        self.workspace_width, self.workspace_height = width, height
        self.width_var.set(str(width))
        self.height_var.set(str(height))
        self.composite_cache.clear()
        self.clear_selection()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def rotate_arbitrary(self):
        angle = simpledialog.askfloat("Rotate", "Angle (degrees, CW):",
                                      initialvalue=15, minvalue=-360, maxvalue=360)
        if angle is None:
            return
        self.save_history("Rotate Arbitrary")
        new_layers = []
        for layer in self.layers:
            img = layer["image"].rotate(-angle, resample=RESAMPLE_BILINEAR,
                                        expand=False, fillcolor=(0, 0, 0, 0))
            new_layers.append(self.layer_dict(layer["name"], img,
                                              layer["visible"],
                                              layer.get("opacity", 255),
                                              layer.get("mode", "Normal")))
        self.layers = new_layers
        self.composite_cache.clear()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def offset_image(self):
        dx = simpledialog.askinteger("Offset", "Horizontal shift (px, wrap):",
                                     initialvalue=100, minvalue=-5000, maxvalue=5000)
        if dx is None:
            return
        dy = simpledialog.askinteger("Offset", "Vertical shift (px, wrap):",
                                     initialvalue=0, minvalue=-5000, maxvalue=5000)
        if dy is None:
            return
        self.save_history("Offset")
        new_layers = []
        for layer in self.layers:
            img = ImageChops.offset(layer["image"], dx, dy)
            new_layers.append(self.layer_dict(layer["name"], img,
                                              layer["visible"],
                                              layer.get("opacity", 255),
                                              layer.get("mode", "Normal")))
        self.layers = new_layers
        self.composite_cache.clear()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def transform_canvas(self, kind):
        if kind in ("Rotate 90 CW", "Rotate 90 CCW"):
            new_width, new_height = self.workspace_height, self.workspace_width
        else:
            new_width, new_height = self.workspace_width, self.workspace_height
        self.save_history(kind)
        new_layers = []
        for layer in self.layers:
            image = layer["image"]
            if kind == "Flip Horizontal":
                image = image.transpose(TRANS.FLIP_LEFT_RIGHT)
            elif kind == "Flip Vertical":
                image = image.transpose(TRANS.FLIP_TOP_BOTTOM)
            elif kind == "Rotate 90 CW":
                image = image.transpose(TRANS.ROTATE_270)
            elif kind == "Rotate 90 CCW":
                image = image.transpose(TRANS.ROTATE_90)
            new_layers.append(self.layer_dict(layer["name"], image,
                                              layer["visible"],
                                              layer.get("opacity", 255),
                                              layer.get("mode", "Normal")))
        self.layers = new_layers
        self.workspace_width, self.workspace_height = new_width, new_height
        self.width_var.set(str(new_width))
        self.height_var.set(str(new_height))
        self.composite_cache.clear()
        self.clear_selection()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def apply_effect(self, effect):
        image = self.active_image().convert("RGBA")
        rgb = image.convert("RGB")
        a = image.getchannel("A")
        new_image = None

        def with_alpha(out_rgb):
            out = out_rgb.convert("RGBA")
            out.putalpha(a)
            return out

        if effect == "Brightness/Contrast":
            brightness = simpledialog.askfloat("Brightness", "Factor (0.0 - 2.0):",
                                               initialvalue=1.0, minvalue=0.0, maxvalue=2.0)
            if brightness is None:
                return
            contrast = simpledialog.askfloat("Contrast", "Factor (0.0 - 2.0):",
                                             initialvalue=1.0, minvalue=0.0, maxvalue=2.0)
            if contrast is None:
                return
            out = ImageEnhance.Brightness(rgb).enhance(brightness)
            new_image = with_alpha(ImageEnhance.Contrast(out).enhance(contrast))

        elif effect == "Color Saturation":
            factor = simpledialog.askfloat("Color Saturation", "Factor (0.0 - 2.0):",
                                           initialvalue=1.0, minvalue=0.0, maxvalue=2.0)
            if factor is None:
                return
            new_image = with_alpha(ImageEnhance.Color(rgb).enhance(factor))

        elif effect == "Auto Contrast":
            new_image = with_alpha(ImageOps.autocontrast(rgb))
        elif effect == "Equalize":
            new_image = with_alpha(ImageOps.equalize(rgb))
        elif effect == "Grayscale":
            new_image = with_alpha(ImageOps.grayscale(rgb))
        elif effect == "Invert":
            r, g, b = rgb.split()
            new_image = Image.merge("RGBA", (ImageOps.invert(r), ImageOps.invert(g),
                                             ImageOps.invert(b), a))
        elif effect == "Sepia":
            new_image = with_alpha(
                ImageOps.colorize(ImageOps.grayscale(rgb), "#704214", "#C0A080"))
        elif effect == "Posterize":
            bits = max(1, min(8, int(self.posterize_bits_var.get())))
            new_image = with_alpha(ImageOps.posterize(rgb, bits))
        elif effect == "Solarize":
            threshold = max(0, min(255, int(self.solarize_var.get())))
            new_image = with_alpha(ImageOps.solarize(rgb, threshold))
        elif effect == "Threshold":
            threshold = max(0, min(255, int(self.threshold_var.get())))
            gray = ImageOps.grayscale(rgb).point(lambda p, t=threshold: 255 if p > t else 0)
            new_image = with_alpha(Image.merge("RGB", (gray, gray, gray)))
        elif effect == "Levels":
            black = max(0, min(255, int(self.level_black_var.get())))
            white = max(black + 1, min(255, int(self.level_white_var.get())))
            span = white - black
            if span <= 0:
                span = 1
            new_image = with_alpha(rgb.point(lambda p, b=black, s=span:
                                             max(0, min(255, (p - b) * 255 // s))))
        elif effect == "Hue Rotate":
            h, s, v = rgb.convert("HSV").split()
            shift = int(self.hue_var.get() * 255 / 360) % 256
            h = h.point(lambda p, sh=shift: (p + sh) % 256)
            new_image = with_alpha(Image.merge("HSV", (h, s, v)).convert("RGB"))
        elif effect == "Temperature":
            t = int(self.temp_var.get() * 0.8)
            r, g, b = rgb.split()
            r = r.point(lambda p, t=t: max(0, min(255, p + t)))
            b = b.point(lambda p, t=t: max(0, min(255, p - t)))
            new_image = with_alpha(Image.merge("RGB", (r, g, b)))
        elif effect == "Vignette":
            strength = max(0, min(100, int(self.vignette_var.get())))
            grad = Image.radial_gradient("L").resize(image.size, RESAMPLE_BILINEAR)
            dark = grad.point(lambda p, s=strength: int(255 - (p * s / 100)))
            new_image = with_alpha(
                ImageChops.multiply(rgb, Image.merge("RGB", (dark, dark, dark))))
        elif effect == "Noise":
            amount = max(0, min(100, int(self.noise_var.get())))
            if not amount:
                return
            nw, nh = max(1, image.width // 4), max(1, image.height // 4)
            small = Image.frombytes("L", (nw, nh), os.urandom(nw * nh)).resize(
                image.size, RESAMPLE_NEAR)
            noise = small.point(lambda p, k=amount: int((p - 128) * k / 100))
            pos = Image.merge("RGB", (noise.point(lambda p: max(0, p)),) * 3)
            neg = Image.merge("RGB", (noise.point(lambda p: max(0, -p)),) * 3)
            new_image = with_alpha(ImageChops.subtract(ImageChops.add(rgb, pos), neg))

        elif effect == "Colorize":
            black = simpledialog.askstring("Colorize", "Dark color (hex):",
                                           initialvalue="#202020")
            white = simpledialog.askstring("Colorize", "Light color (hex):",
                                           initialvalue="#FFFFFF")
            if not black or not white:
                return
            try:
                ImageColor.getcolor(black, "RGB")
                ImageColor.getcolor(white, "RGB")
            except Exception:
                messagebox.showerror("Colorize", "Invalid color hex.")
                return
            new_image = with_alpha(
                ImageOps.colorize(ImageOps.grayscale(rgb), black, white))

        elif effect == "Color Balance":
            r_shift = simpledialog.askinteger("Color Balance", "R (0-255):", initialvalue=0, minvalue=-255, maxvalue=255)
            g_shift = simpledialog.askinteger("Color Balance", "G (0-255):", initialvalue=0, minvalue=-255, maxvalue=255)
            b_shift = simpledialog.askinteger("Color Balance", "B (0-255):", initialvalue=0, minvalue=-255, maxvalue=255)
            if r_shift is None or g_shift is None or b_shift is None:
                return
            r, g, b = rgb.split()
            r = r.point(lambda p, s=r_shift: max(0, min(255, p + s)))
            g = g.point(lambda p, s=g_shift: max(0, min(255, p + s)))
            b = b.point(lambda p, s=b_shift: max(0, min(255, p + s)))
            new_image = with_alpha(Image.merge("RGB", (r, g, b)))

        elif effect == "Duotone":
            hi = self.duotone_hi_var.get()
            lo = self.duotone_lo_var.get()
            try:
                ImageColor.getcolor(hi, "RGB")
                ImageColor.getcolor(lo, "RGB")
            except Exception:
                messagebox.showerror("Duotone", "Invalid color hex.")
                return
            new_image = with_alpha(
                ImageOps.colorize(ImageOps.grayscale(rgb), lo, hi))

        elif effect == "Grain":
            amount = max(0, min(100, int(self.noise_var.get())))
            if not amount:
                return
            nw, nh = max(1, image.width // 2), max(1, image.height // 2)
            small = Image.frombytes("L", (nw, nh), os.urandom(nw * nh)).resize(
                image.size, RESAMPLE_NEAR)
            noise = small.point(lambda p, k=amount: int((p - 128) * k / 100))
            pos = Image.merge("RGB", (noise.point(lambda p: max(0, p)),) * 3)
            neg = Image.merge("RGB", (noise.point(lambda p: max(0, -p)),) * 3)
            new_image = with_alpha(ImageChops.subtract(ImageChops.add(rgb, pos), neg))

        elif effect == "Gaussian Blur...":
            radius = max(0, min(20, int(self.blur_radius_var.get())))
            new_image = image.filter(ImageFilter.GaussianBlur(radius))
        elif effect == "Blur":
            new_image = image.filter(ImageFilter.GaussianBlur(2))
        elif effect == "Box Blur":
            new_image = image.filter(ImageFilter.BoxBlur(2))
        elif effect == "Fast Blur":
            new_image = image.filter(ImageFilter.BoxBlur(1))
        elif effect == "Median":
            size = max(3, min(9, int(self.blur_radius_var.get()) * 2 + 1))
            new_image = image.filter(ImageFilter.MedianFilter(size))
        elif effect == "Motion Blur":
            radius = max(1, min(30, int(self.blur_radius_var.get()) * 3))
            acc_img = image.copy()
            count = 1
            for d in range(1, radius + 1):
                shifted = ImageChops.offset(image, d, 0)
                acc_img = Image.blend(acc_img, shifted, 1.0 / (count + 1))
                count += 1
            new_image = acc_img.convert("RGBA")
        elif effect == "Soften":
            new_image = image.filter(ImageFilter.GaussianBlur(1))
        elif effect == "Sharpen":
            new_image = image.filter(ImageFilter.UnsharpMask(radius=2, percent=150))
        elif effect == "Sharpen More":
            new_image = image.filter(ImageFilter.UnsharpMask(radius=4, percent=250))
        elif effect == "Unsharp":
            amount = simpledialog.askinteger("Unsharp", "Amount (50-300):", initialvalue=150, minvalue=50, maxvalue=300)
            if amount is None:
                return
            new_image = image.filter(ImageFilter.UnsharpMask(radius=3, percent=amount))
        elif effect == "Emboss":
            new_image = image.filter(ImageFilter.Emboss)
        elif effect == "Edges":
            new_image = image.filter(ImageFilter.FIND_EDGES)
        elif effect == "Contour":
            new_image = image.filter(ImageFilter.CONTOUR)
        elif effect == "Detail":
            new_image = image.filter(ImageFilter.DETAIL)
        elif effect == "Smooth":
            new_image = image.filter(ImageFilter.SMOOTH)
        elif effect == "Smooth More":
            new_image = image.filter(ImageFilter.SMOOTH_MORE)
        elif effect == "Edge Enhance":
            new_image = image.filter(ImageFilter.EDGE_ENHANCE)
        elif effect == "Edge Enhance More":
            new_image = image.filter(ImageFilter.EDGE_ENHANCE_MORE)
        elif effect == "Pixelize":
            small = image.resize((max(1, image.width // 8), max(1, image.height // 8)),
                                 RESAMPLE_BOX)
            new_image = small.resize(image.size, RESAMPLE_NEAR)
        elif effect == "Reflect":
            new_image = image.transpose(TRANS.FLIP_LEFT_RIGHT)
        elif effect == "Halftone":
            small = image.resize((max(1, image.width // 16), max(1, image.height // 16)),
                                 RESAMPLE_BOX).convert("L")
            small = small.point(lambda p: 255 if p > 128 else 0)
            halftone = small.resize(image.size, RESAMPLE_NEAR)
            new_image = with_alpha(Image.merge("RGB", (halftone, halftone, halftone)))
        elif effect == "Bokeh":
            radius = max(2, min(20, int(self.blur_radius_var.get())))
            blurred = image.filter(ImageFilter.GaussianBlur(radius))
            new_image = Image.blend(image, blurred, 0.6)
        elif effect == "Strengthen":
            new_image = with_alpha(ImageEnhance.Contrast(rgb).enhance(1.3))
        elif effect == "Noise Reduce":
            new_image = image.filter(ImageFilter.MedianFilter(3))

        if new_image is None:
            return
        self.save_history(f"Effect: {effect}")
        self.layers[self.active_layer]["image"] = new_image
        self.composite_cache.clear()
        self.rebuild_display()
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()

    def clear_all_layers(self):
        self.save_history("New Image")
        self.workspace_width, self.workspace_height = 1000, 700
        self.width_var.set("1000")
        self.height_var.set("700")
        self.layers = [self.make_layer("Background", opaque=True),
                       self.make_layer("Layer 1")]
        self.active_layer = 1
        self.file_path = None
        self.composite_cache.clear()
        self.clear_selection()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def new_image_dialog(self):
        dlg = tk.Toplevel(self.root)
        dlg.title("New Image")
        dlg.configure(bg=PANEL)
        dlg.transient(self.root)
        dlg.resizable(False, False)
        dlg.grab_set()

        w_var = tk.StringVar(value=str(self.workspace_width))
        h_var = tk.StringVar(value=str(self.workspace_height))
        c_var = tk.StringVar(value=self.bg_color_var.get())
        result = {"ok": False}

        presets = [("Custom", ""), ("A4 300dpi", "2480 3508"),
                   ("1280x720 (HD)", "1280 720"), ("1920x1080 (FHD)", "1920 1080"),
                   ("2560x1440 (QHD)", "2560 1440"), ("640x480", "640 480")]

        tk.Label(dlg, text="Preset:", bg=PANEL, fg=TEXT).grid(
            row=0, column=0, padx=10, pady=8, sticky="w")
        preset_var = tk.StringVar(value="Custom")

        def apply_preset():
            name = preset_var.get()
            for pname, dims in presets:
                if pname == name and dims:
                    w, h = dims.split()
                    w_var.set(w)
                    h_var.set(h)

        ttk.Combobox(dlg, values=[p[0] for p in presets], state="readonly",
                     textvariable=preset_var, width=16).grid(row=0, column=1, columnspan=2,
                                                             padx=6, pady=8)
        preset_var.trace_add("write", lambda *a: apply_preset())

        tk.Label(dlg, text="Width:", bg=PANEL, fg=TEXT).grid(
            row=1, column=0, padx=10, pady=8, sticky="w")
        ew = ttk.Entry(dlg, textvariable=w_var, width=10)
        ew.grid(row=1, column=1, padx=6, pady=8)
        tk.Label(dlg, text="Height:", bg=PANEL, fg=TEXT).grid(
            row=2, column=0, padx=10, pady=8, sticky="w")
        ttk.Entry(dlg, textvariable=h_var, width=10).grid(row=2, column=1, padx=6, pady=8)
        tk.Label(dlg, text="Background:", bg=PANEL, fg=TEXT).grid(
            row=3, column=0, padx=10, pady=8, sticky="w")
        swatch = tk.Label(dlg, bg=c_var.get(), width=4, relief="groove", bd=1)
        swatch.grid(row=3, column=1, sticky="w", padx=6)

        def pick_color():
            picked = colorchooser.askcolor(color=c_var.get(),
                                           title="Background Color", parent=dlg)
            if picked and picked[1]:
                c_var.set(picked[1].upper())
                swatch.configure(bg=c_var.get())

        ttk.Button(dlg, text="Choose...", command=pick_color).grid(row=3, column=2, padx=6)

        def confirm():
            try:
                w, h = int(w_var.get()), int(h_var.get())
                if not (1 <= w <= 5000 and 1 <= h <= 5000):
                    raise ValueError
                ImageColor.getcolor(c_var.get(), "RGBA")
            except Exception:
                messagebox.showerror("Invalid Input",
                                     "Size must be 1-5000 px and the color must be valid.",
                                     parent=dlg)
                return
            result.update(ok=True, w=w, h=h, color=c_var.get().upper())
            dlg.destroy()

        def cancel():
            dlg.destroy()

        buttons = tk.Frame(dlg, bg=PANEL)
        buttons.grid(row=4, column=0, columnspan=3, pady=12)
        ttk.Button(buttons, text="OK", width=10, command=confirm).pack(side="left", padx=5)
        ttk.Button(buttons, text="Cancel", width=10, command=cancel).pack(side="left", padx=5)
        dlg.bind("<Return>", lambda e: confirm())
        dlg.bind("<Escape>", lambda e: cancel())
        ew.focus_set()
        ew.select_range(0, "end")
        self.root.wait_window(dlg)

        if not result["ok"]:
            return
        self.save_history("New Image")
        self.workspace_width, self.workspace_height = result["w"], result["h"]
        self.width_var.set(str(result["w"]))
        self.height_var.set(str(result["h"]))
        self.bg_color_var.set(result["color"])
        self.sync_bg_swatch()
        self.layers = [self.make_layer("Background", opaque=True),
                       self.make_layer("Layer 1")]
        self.active_layer = 1
        self.file_path = None
        self.composite_cache.clear()
        self.clear_selection()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()

    def set_background_color(self):
        picked = colorchooser.askcolor(color=self.bg_color_var.get(),
                                       title="Background Color")
        if not (picked and picked[1]):
            return
        color = picked[1].upper()
        self.bg_color_var.set(color)
        self.sync_bg_swatch()
        idx = next((i for i, l in enumerate(self.layers) if l["name"] == "Background"), None)
        if idx is None:
            return
        if not messagebox.askyesno("Background",
                                   "Apply this color to the current Background layer too?"):
            return
        self.save_history("Background Color")
        self.layers[idx]["image"] = Image.new(
            "RGBA", (self.workspace_width, self.workspace_height),
            ImageColor.getcolor(color, "RGBA"))
        self.composite_cache.clear()
        self.rebuild_display()
        self.update_layer_thumbnail(idx)
        self.update_layer_highlight()

    def show_image_info(self):
        mp = self.workspace_width * self.workspace_height / 1_000_000
        display_mp = (self.workspace_width * self.workspace_height
                      * self.zoom * self.zoom) / 1_000_000
        op = int(self.layers[self.active_layer].get("opacity", 255))
        mode = self.layers[self.active_layer].get("mode", "Normal")
        info = (
            f"Canvas: {self.workspace_width} x {self.workspace_height} ({mp:.2f} MP)\n"
            f"Display: {self.display_size[0]} x {self.display_size[1]} ({display_mp:.2f} MP)\n"
            f"Zoom: {self.zoom_var.get()}  |  Cap: {self.zoom_cap():.2f}x\n"
            f"Layers: {len(self.layers)}  |  Active: "
            f"{self.layers[self.active_layer]['name']} [{mode}] ({round(op * 100 / 255)}%)\n"
            f"Visible: {sum(1 for l in self.layers if l['visible'])}\n"
            f"Selection: "
            f"{'Active ' + str(self.selection_box) if self.selection_box else 'None'}\n"
            f"File: {self.file_path or '(unsaved)'}\n"
            f"History: {len(self.undo_stack)} / {self.max_history} undo, "
            f"{len(self.redo_stack)} redo\n"
            f"Render budget: {self.max_display_pixels / 1_000_000:.0f} MP"
        )
        self.info_text_var.set(info)
        messagebox.showinfo("Image Info", info)

    def setup_drag_and_drop(self):
        try:
            from tkinterdnd2 import DND_FILES
            self.root.drop_target_register(DND_FILES)
            self.root.dnd_bind("<<Drop>>", self.handle_drop)
            self.canvas.drop_target_register(DND_FILES)
            self.canvas.dnd_bind("<<Drop>>", self.handle_drop)
        except Exception:
            pass

    def handle_drop(self, event):
        try:
            paths = self.root.tk.splitlist(event.data)
            if paths:
                self.open_image_path(paths[0])
        except Exception as error:
            messagebox.showerror("Drop Failed", str(error))

    def open_image(self):
        path = filedialog.askopenfilename(
            title="Open Image",
            filetypes=[("Image Files", "*.png *.jpg *.jpeg *.bmp *.gif *.webp"),
                       ("All Files", "*.*")])
        if path:
            self.open_image_path(path)

    def open_image_path(self, path):
        try:
            with Image.open(path) as img:
                opened = ImageOps.exif_transpose(img).convert("RGBA")
            self.save_history(f"Open: {os.path.basename(path)}")
            self.workspace_width, self.workspace_height = opened.size
            self.width_var.set(str(self.workspace_width))
            self.height_var.set(str(self.workspace_height))
            self.layers = [self.make_layer("Background", opaque=True),
                           self.layer_dict(os.path.basename(path), opened, True, 255)]
            self.active_layer = 1
            self.file_path = path
            self.composite_cache.clear()
            self.clear_selection()
            self.refresh_layers()
            self.sync_layer_opacity_ui()
            self.rebuild_display()
            self.update_status()
        except Exception as error:
            messagebox.showerror("Open Failed", f"Could not open this image.\n\n{error}")

    def quick_save(self):
        if self.file_path:
            self.save_image_to_path(self.file_path)
        else:
            self.save_image()

    def save_image(self):
        path = filedialog.asksaveasfilename(
            title="Save As", defaultextension=".png",
            filetypes=[("PNG Image", "*.png"), ("JPEG Image", "*.jpg *.jpeg"),
                       ("BMP Image", "*.bmp"), ("GIF Image", "*.gif")])
        if path:
            self.save_image_to_path(path)

    def save_image_to_path(self, path):
        if not path:
            return
        try:
            merged = self.composite_image()
            ext = os.path.splitext(path)[1].lower()
            if ext in (".jpg", ".jpeg"):
                background = Image.new("RGBA", merged.size, "white")
                background.alpha_composite(merged)
                background.convert("RGB").save(path, quality=95)
            elif ext == ".gif":
                merged.convert("P", palette=Image.ADAPTIVE).save(path)
            else:
                merged.save(path)
            self.file_path = path
            self.update_status()
        except Exception as error:
            messagebox.showerror("Save Failed", f"Could not save image.\n\n{error}")

    def update_status(self):
        if not hasattr(self, "status_label"):
            return
        name = self.layers[self.active_layer]["name"] if self.layers else "None"
        op = int(self.layers[self.active_layer].get("opacity", 255)) if self.layers else 255
        mode = self.layers[self.active_layer].get("mode", "Normal") if self.layers else "Normal"
        selection_text = ("Selection: Active" if self.selection_mask is not None
                          else "Selection: None")
        if self.zoom < 1.0 and self.fast_render_var.get():
            render = "BOX"
        elif self.zoom > 1.0 and self.smooth_upscale_var.get():
            render = "BILINEAR"
        else:
            render = "NEAR"
        grid_text = "Grid: ON" if self.show_grid_var.get() else "Grid: OFF"
        self.status_label.configure(text=(
            f"Tool: {self.current_tool}"
            f"   |   Layer: {name} [{mode}] ({round(op * 100 / 255)}%)"
            f"   |   Canvas: {self.workspace_width} x {self.workspace_height}"
            f"   |   {selection_text}"
            f"   |   {grid_text}"
            f"   |   {self.zoom_var.get()} / {render}"
        ))
        self.update_perf_info()

    def typing_focus(self):
        widget = self.root.focus_get()
        return isinstance(widget, (tk.Entry, ttk.Entry, ttk.Spinbox,
                                   ttk.Combobox, tk.Text))

    def bind_shortcuts(self):
        r = self.root
        r.bind("<Control-z>", self.undo_shortcut)
        r.bind("<Control-Z>", self.undo_shortcut)
        r.bind("<Control-y>", self.redo_shortcut)
        r.bind("<Control-Y>", self.redo_shortcut)
        r.bind("<Control-Shift-Z>", self.redo_shortcut)
        r.bind("<Control-Shift-z>", self.redo_shortcut)
        r.bind("<Control-s>", self.save_shortcut)
        r.bind("<Control-S>", self.save_shortcut)
        r.bind("<Control-Shift-S>", self.save_as_shortcut)
        r.bind("<Control-Shift-s>", self.save_as_shortcut)
        r.bind("<Control-o>", self.open_shortcut)
        r.bind("<Control-O>", self.open_shortcut)
        r.bind("<Control-i>", self.image_info_shortcut)
        r.bind("<Control-I>", self.image_info_shortcut)
        r.bind("<Control-Shift-N>", lambda e: self.add_layer())
        r.bind("<Control-Shift-n>", lambda e: self.add_layer())
        r.bind("<Control-j>", self.duplicate_layer_shortcut)
        r.bind("<Control-J>", self.duplicate_layer_shortcut)
        r.bind("<Control-Shift-g>", self.toggle_grid_shortcut)
        r.bind("<Control-Shift-G>", self.toggle_grid_shortcut)
        r.bind("<Control-a>", self.select_all_shortcut)
        r.bind("<Control-A>", self.select_all_shortcut)
        r.bind("<Control-d>", self.deselect_shortcut)
        r.bind("<Control-D>", self.deselect_shortcut)
        r.bind("<Control-c>", self.copy_shortcut)
        r.bind("<Control-C>", self.copy_shortcut)
        r.bind("<Control-Shift-C>", self.copy_merged_shortcut)
        r.bind("<Control-Shift-c>", self.copy_merged_shortcut)
        r.bind("<Control-x>", self.cut_shortcut)
        r.bind("<Control-X>", self.cut_shortcut)
        r.bind("<Control-v>", self.paste_shortcut)
        r.bind("<Control-V>", self.paste_shortcut)
        r.bind("<Control-Shift-V>", self.paste_at_cursor_shortcut)
        r.bind("<Control-Shift-v>", self.paste_at_cursor_shortcut)
        r.bind("<Delete>", self.delete_selection_shortcut)
        r.bind("<Escape>", self.cancel_shape)
        r.bind("<Control-0>", self.fit_shortcut)
        r.bind("<Control-1>", lambda e: self.zoom_shortcut(1.0))
        r.bind("<Control-2>", lambda e: self.zoom_shortcut(2.0))
        r.bind("<Control-plus>", lambda e: self.zoom_shortcut(self.zoom * 1.2))
        r.bind("<Control-equal>", lambda e: self.zoom_shortcut(self.zoom * 1.2))
        r.bind("<Control-minus>", lambda e: self.zoom_shortcut(self.zoom / 1.2))
        r.bind("<F5>", self.rebuild_shortcut)
        r.bind("[", lambda e: self.brush_size_delta(-1))
        r.bind("]", lambda e: self.brush_size_delta(1))
        r.bind("{", lambda e: self.brush_size_delta(-5))
        r.bind("}", lambda e: self.brush_size_delta(5))
        r.bind("<Left>", lambda e: self.nudge_move(e, -1, 0))
        r.bind("<Right>", lambda e: self.nudge_move(e, 1, 0))
        r.bind("<Up>", lambda e: self.nudge_move(e, 0, -1))
        r.bind("<Down>", lambda e: self.nudge_move(e, 0, 1))

        for key, tool in TOOL_HOTKEYS.items():
            r.bind(f"<Key-{key}>", lambda e, t=tool: self.tool_hotkey(t))

    def _run_shortcut(self, action, *args, blocked=None):
        if self.typing_focus():
            return blocked
        action(*args)
        return "break"

    def tool_hotkey(self, tool):
        return self._run_shortcut(self.select_tool, tool, blocked="break")

    def undo_shortcut(self, event):
        return self._run_shortcut(self.undo)

    def redo_shortcut(self, event):
        return self._run_shortcut(self.redo)

    def duplicate_layer_shortcut(self, event):
        return self._run_shortcut(self.duplicate_layer)

    def toggle_grid_shortcut(self, event):
        if self.typing_focus():
            return
        self.show_grid_var.set(not self.show_grid_var.get())
        self.draw_grid_overlay()
        return "break"

    def save_shortcut(self, event):
        return self._run_shortcut(self.quick_save)

    def save_as_shortcut(self, event):
        return self._run_shortcut(self.save_image)

    def open_shortcut(self, event):
        return self._run_shortcut(self.open_image)

    def image_info_shortcut(self, event):
        return self._run_shortcut(self.show_image_info)

    def select_all_shortcut(self, event):
        return self._run_shortcut(self.select_all)

    def deselect_shortcut(self, event):
        return self._run_shortcut(self.clear_selection)

    def copy_shortcut(self, event):
        return self._run_shortcut(self.copy_selection)

    def copy_merged_shortcut(self, event):
        if self.typing_focus():
            return
        old = self.copy_merged_var.get()
        self.copy_merged_var.set(True)
        try:
            self.copy_selection()
        finally:
            self.copy_merged_var.set(old)
        self.status_label.configure(text="Copied merged (visible) pixels to clipboard")
        return "break"

    def cut_shortcut(self, event):
        return self._run_shortcut(self.cut_selection)

    def paste_shortcut(self, event):
        return self._run_shortcut(self.paste_selection)

    def paste_at_cursor_shortcut(self, event):
        if self.typing_focus():
            return
        old = self.paste_at_cursor_var.get()
        self.paste_at_cursor_var.set(True)
        try:
            self.paste_selection()
        finally:
            self.paste_at_cursor_var.set(old)
        return "break"

    def delete_selection_shortcut(self, event):
        return self._run_shortcut(self.delete_selection)

    def fit_shortcut(self, event):
        return self._run_shortcut(self.fit_workspace)

    def zoom_shortcut(self, value):
        return self._run_shortcut(self.set_zoom, value)

    def rebuild_shortcut(self, event):
        if self.typing_focus():
            return
        self.flush_display_now()
        self.apply_performance_settings()
        return "break"

    def brush_size_delta(self, delta):
        if self.typing_focus():
            return
        self.brush_size = max(1, min(100, self.brush_size + delta))
        self.size_var.set(str(self.brush_size))
        self.update_status()
        return "break"
if __name__ == "__main__":
    try:
        from tkinterdnd2 import TkinterDnD
        root = TkinterDnD.Tk()
    except ImportError:
        root = tk.Tk()

    app = Paintira(root)
    root.mainloop()
# Author: Ździsław Dupensztyc

