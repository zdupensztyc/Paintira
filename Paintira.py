import tkinter as tk
from tkinter import ttk, colorchooser, filedialog, messagebox
from PIL import Image, ImageDraw, ImageTk, ImageOps
# Author: Ździsław Dupensztyc

class Paintira:
    def __init__(self, root):
        self.root = root
        self.root.title("Paintira")
        self.root.geometry("1250x820")
        self.root.minsize(980, 650)
        self.root.configure(bg="#20242c")

        self.workspace_width = 800
        self.workspace_height = 600
        self.current_color = "#202020"
        self.brush_size = 8
        self.current_tool = "Brush"
        self.file_path = None
        self.image = Image.new("RGB", (self.workspace_width, self.workspace_height), "white")
        self.draw = ImageDraw.Draw(self.image)
        self.tk_image = None
        self.image_item = None
        self.preview_id = None
        self.start_x = None
        self.start_y = None
        self.last_x = None
        self.last_y = None
        self.snapshot = None
        self.undo_stack = []
        self.redo_stack = []
        self.max_history = 40

        self.width_var = tk.StringVar(value=str(self.workspace_width))
        self.height_var = tk.StringVar(value=str(self.workspace_height))
        self.size_var = tk.IntVar(value=self.brush_size)
        self.hex_var = tk.StringVar(value=self.current_color)

        self.setup_style()
        self.setup_ui()
        self.display_image()
        self.select_tool("Brush")
        self.update_status()

        self.root.bind("<Control-z>", self.undo_shortcut)
        self.root.bind("<Control-y>", self.redo_shortcut)
        self.root.bind("<Control-s>", self.save_shortcut)
        self.root.bind("<Control-o>", self.open_shortcut)
        self.root.bind("<Escape>", self.cancel_shape)

    def setup_style(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure("TFrame", background="#20242c")
        style.configure("Panel.TFrame", background="#292f3a")
        style.configure("TLabel", background="#292f3a", foreground="#e8ecf2", font=("Segoe UI", 9))
        style.configure("Title.TLabel", background="#292f3a", foreground="#ffffff", font=("Segoe UI", 16, "bold"))
        style.configure("Section.TLabel", background="#292f3a", foreground="#aeb8c7", font=("Segoe UI", 9, "bold"))
        style.configure("TButton", background="#3b4554", foreground="#ffffff", padding=(9, 7), borderwidth=0, font=("Segoe UI", 9))
        style.map("TButton", background=[("active", "#536176"), ("pressed", "#303946")])
        style.configure("Selected.TButton", background="#5279a8", foreground="#ffffff", padding=(9, 7), borderwidth=0)
        style.map("Selected.TButton", background=[("active", "#628cbd")])
        style.configure("TEntry", fieldbackground="#171b22", foreground="#ffffff", insertcolor="#ffffff", padding=5)
        style.configure("TSpinbox", fieldbackground="#171b22", foreground="#ffffff", arrowcolor="#ffffff", padding=4)
        style.configure("Horizontal.TScale", background="#292f3a")
        style.configure("TScrollbar", background="#3b4554", troughcolor="#171b22", bordercolor="#171b22", arrowcolor="#ffffff")

    def setup_ui(self):
        header = tk.Frame(self.root, bg="#292f3a", height=58)
        header.pack(side="top", fill="x")
        header.pack_propagate(False)

        tk.Label(header, text="Paintira", bg="#292f3a", fg="#ffffff", font=("Segoe UI", 18, "bold")).pack(side="left", padx=20)
        tk.Label(header, text="CREATIVE CANVAS", bg="#292f3a", fg="#8995a6", font=("Segoe UI", 8, "bold")).pack(side="left", padx=(2, 20))

        header_actions = tk.Frame(header, bg="#292f3a")
        header_actions.pack(side="right", padx=14)
        ttk.Button(header_actions, text="Undo", command=self.undo).pack(side="left", padx=4, pady=10)
        ttk.Button(header_actions, text="Redo", command=self.redo).pack(side="left", padx=4, pady=10)
        ttk.Button(header_actions, text="Open", command=self.open_image).pack(side="left", padx=4, pady=10)
        ttk.Button(header_actions, text="Save", command=self.save_image).pack(side="left", padx=4, pady=10)

        body = ttk.Frame(self.root)
        body.pack(fill="both", expand=True)

        self.sidebar = tk.Frame(body, bg="#292f3a", width=230)
        self.sidebar.pack(side="left", fill="y")
        self.sidebar.pack_propagate(False)

        self.add_sidebar_content()

        workspace_area = tk.Frame(body, bg="#171b22")
        workspace_area.pack(side="left", fill="both", expand=True)

        canvas_frame = tk.Frame(workspace_area, bg="#171b22")
        canvas_frame.pack(fill="both", expand=True, padx=16, pady=(16, 8))

        self.canvas = tk.Canvas(canvas_frame, bg="#171b22", highlightthickness=0, cursor="crosshair")
        self.canvas.grid(row=0, column=0, sticky="nsew")
        self.v_scroll = ttk.Scrollbar(canvas_frame, orient="vertical", command=self.canvas.yview)
        self.v_scroll.grid(row=0, column=1, sticky="ns")
        self.h_scroll = ttk.Scrollbar(canvas_frame, orient="horizontal", command=self.canvas.xview)
        self.h_scroll.grid(row=1, column=0, sticky="ew")
        self.canvas.configure(xscrollcommand=self.h_scroll.set, yscrollcommand=self.v_scroll.set)
        canvas_frame.rowconfigure(0, weight=1)
        canvas_frame.columnconfigure(0, weight=1)

        self.canvas.bind("<Button-1>", self.start_paint)
        self.canvas.bind("<B1-Motion>", self.paint)
        self.canvas.bind("<ButtonRelease-1>", self.stop_paint)
        self.canvas.bind("<Configure>", lambda event: self.canvas.configure(scrollregion=self.canvas.bbox("all")))

        status = tk.Frame(workspace_area, bg="#292f3a", height=34)
        status.pack(side="bottom", fill="x")
        status.pack_propagate(False)
        self.status_label = tk.Label(status, text="", bg="#292f3a", fg="#b8c2d0", font=("Segoe UI", 9), anchor="w")
        self.status_label.pack(side="left", padx=14, fill="y")
        self.position_label = tk.Label(status, text="", bg="#292f3a", fg="#8995a6", font=("Segoe UI", 9), anchor="e")
        self.position_label.pack(side="right", padx=14, fill="y")
        self.canvas.bind("<Motion>", self.update_position)

    def add_sidebar_content(self):
        tk.Label(self.sidebar, text="TOOLS", bg="#292f3a", fg="#aeb8c7", font=("Segoe UI", 9, "bold"), anchor="w").pack(fill="x", padx=16, pady=(18, 8))
        tools_frame = tk.Frame(self.sidebar, bg="#292f3a")
        tools_frame.pack(fill="x", padx=12)
        self.tool_buttons = {}
        tool_names = ["Brush", "Eraser", "Line", "Rectangle", "Ellipse"]
        for index, tool in enumerate(tool_names):
            button = ttk.Button(tools_frame, text=tool, style="Tool.TButton", command=lambda name=tool: self.select_tool(name))
            button.grid(row=index // 2, column=index % 2, sticky="ew", padx=3, pady=3)
            self.tool_buttons[tool] = button
        tools_frame.columnconfigure(0, weight=1)
        tools_frame.columnconfigure(1, weight=1)

        self.add_separator()
        tk.Label(self.sidebar, text="BRUSH SETTINGS", bg="#292f3a", fg="#aeb8c7", font=("Segoe UI", 9, "bold"), anchor="w").pack(fill="x", padx=16, pady=(13, 8))
        size_row = tk.Frame(self.sidebar, bg="#292f3a")
        size_row.pack(fill="x", padx=16)
        tk.Label(size_row, text="Size", bg="#292f3a", fg="#e8ecf2").pack(side="left")
        self.size_value_label = tk.Label(size_row, text=str(self.brush_size), bg="#292f3a", fg="#ffffff", font=("Segoe UI", 9, "bold"))
        self.size_value_label.pack(side="right")
        self.size_scale = ttk.Scale(self.sidebar, from_=1, to=100, orient="horizontal", command=self.change_brush_size)
        self.size_scale.set(self.brush_size)
        self.size_scale.pack(fill="x", padx=16, pady=(7, 12))

        self.add_separator()
        tk.Label(self.sidebar, text="COLOR", bg="#292f3a", fg="#aeb8c7", font=("Segoe UI", 9, "bold"), anchor="w").pack(fill="x", padx=16, pady=(13, 8))
        color_row = tk.Frame(self.sidebar, bg="#292f3a")
        color_row.pack(fill="x", padx=16)
        self.color_preview = tk.Label(color_row, bg=self.current_color, width=4, height=2, relief="flat")
        self.color_preview.pack(side="left", padx=(0, 8))
        ttk.Button(color_row, text="Choose", command=self.choose_color).pack(side="left", fill="x", expand=True)
        self.hex_entry = ttk.Entry(self.sidebar, textvariable=self.hex_var)
        self.hex_entry.pack(fill="x", padx=16, pady=(8, 4))
        self.hex_entry.bind("<Return>", self.apply_hex_color)

        self.add_separator()
        tk.Label(self.sidebar, text="WORKSPACE", bg="#292f3a", fg="#aeb8c7", font=("Segoe UI", 9, "bold"), anchor="w").pack(fill="x", padx=16, pady=(13, 8))
        dimensions = tk.Frame(self.sidebar, bg="#292f3a")
        dimensions.pack(fill="x", padx=16)
        tk.Label(dimensions, text="Width", bg="#292f3a", fg="#e8ecf2").grid(row=0, column=0, sticky="w", pady=4)
        tk.Label(dimensions, text="Height", bg="#292f3a", fg="#e8ecf2").grid(row=1, column=0, sticky="w", pady=4)
        self.width_spin = ttk.Spinbox(dimensions, from_=1, to=5000, textvariable=self.width_var, width=8)
        self.height_spin = ttk.Spinbox(dimensions, from_=1, to=5000, textvariable=self.height_var, width=8)
        self.width_spin.grid(row=0, column=1, sticky="ew", padx=(8, 0), pady=3)
        self.height_spin.grid(row=1, column=1, sticky="ew", padx=(8, 0), pady=3)
        dimensions.columnconfigure(1, weight=1)
        ttk.Button(self.sidebar, text="Apply Size", command=self.resize_workspace).pack(fill="x", padx=16, pady=(8, 4))
        ttk.Button(self.sidebar, text="Fill Background", command=self.fill_background).pack(fill="x", padx=16, pady=4)
        ttk.Button(self.sidebar, text="Clear Canvas", command=self.clear_canvas).pack(fill="x", padx=16, pady=4)

        self.add_separator()
        tk.Label(self.sidebar, text="SHORTCUTS", bg="#292f3a", fg="#aeb8c7", font=("Segoe UI", 9, "bold"), anchor="w").pack(fill="x", padx=16, pady=(13, 6))
        tk.Label(self.sidebar, text="Ctrl + Z     Undo\nCtrl + Y     Redo\nCtrl + S     Save\nCtrl + O     Open\nEsc              Cancel shape", justify="left", bg="#292f3a", fg="#8995a6", font=("Segoe UI", 8), anchor="w").pack(fill="x", padx=16)

    def add_separator(self):
        tk.Frame(self.sidebar, bg="#414957", height=1).pack(fill="x", padx=14, pady=(12, 0))

    def select_tool(self, tool):
        self.current_tool = tool
        for name, button in self.tool_buttons.items():
            button.configure(style="Selected.TButton" if name == tool else "Tool.TButton")
        self.update_status()

    def change_brush_size(self, value):
        self.brush_size = max(1, int(float(value)))
        self.size_value_label.configure(text=str(self.brush_size))

    def choose_color(self):
        result = colorchooser.askcolor(color=self.current_color, title="Choose color")
        if result and result[1]:
            self.set_color(result[1])

    def set_color(self, color):
        self.current_color = color
        self.hex_var.set(color.upper())
        self.color_preview.configure(bg=color)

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
            messagebox.showerror("Invalid color", "Enter a valid HEX color, for example #FF8800.")

    def display_image(self):
        self.tk_image = ImageTk.PhotoImage(self.image)
        if self.image_item is None:
            self.image_item = self.canvas.create_image(0, 0, anchor="nw", image=self.tk_image)
        else:
            self.canvas.itemconfigure(self.image_item, image=self.tk_image)
        self.canvas.configure(scrollregion=(0, 0, self.workspace_width, self.workspace_height))
        self.draw = ImageDraw.Draw(self.image)

    def save_history(self):
        self.undo_stack.append(self.image.copy())
        if len(self.undo_stack) > self.max_history:
            self.undo_stack.pop(0)
        self.redo_stack.clear()

    def undo(self):
        if not self.undo_stack:
            return
        self.redo_stack.append(self.image.copy())
        self.image = self.undo_stack.pop()
        self.display_image()
        self.update_status()

    def redo(self):
        if not self.redo_stack:
            return
        self.undo_stack.append(self.image.copy())
        self.image = self.redo_stack.pop()
        self.display_image()
        self.update_status()

    def start_paint(self, event):
        x = int(self.canvas.canvasx(event.x))
        y = int(self.canvas.canvasy(event.y))
        if not (0 <= x < self.workspace_width and 0 <= y < self.workspace_height):
            return
        self.start_x = x
        self.start_y = y
        self.last_x = x
        self.last_y = y
        self.snapshot = self.image.copy()
        if self.current_tool in ("Brush", "Eraser"):
            color = "white" if self.current_tool == "Eraser" else self.current_color
            self.draw.ellipse((x - self.brush_size // 2, y - self.brush_size // 2, x + self.brush_size // 2, y + self.brush_size // 2), fill=color)
            self.display_image()
        self.update_status()

    def paint(self, event):
        if self.start_x is None:
            return
        x = int(self.canvas.canvasx(event.x))
        y = int(self.canvas.canvasy(event.y))
        x = max(0, min(self.workspace_width - 1, x))
        y = max(0, min(self.workspace_height - 1, y))
        if self.current_tool in ("Brush", "Eraser"):
            color = "white" if self.current_tool == "Eraser" else self.current_color
            self.draw.line((self.last_x, self.last_y, x, y), fill=color, width=self.brush_size)
            radius = self.brush_size / 2
            self.draw.ellipse((x - radius, y - radius, x + radius, y + radius), fill=color)
            self.last_x, self.last_y = x, y
            self.display_image()
        elif self.current_tool in ("Line", "Rectangle", "Ellipse"):
            if self.preview_id is not None:
                self.canvas.delete(self.preview_id)
            x1, y1 = self.start_x, self.start_y
            if self.current_tool == "Line":
                self.preview_id = self.canvas.create_line(x1, y1, x, y, fill=self.current_color, width=self.brush_size)
            elif self.current_tool == "Rectangle":
                self.preview_id = self.canvas.create_rectangle(x1, y1, x, y, outline=self.current_color, width=self.brush_size)
            else:
                self.preview_id = self.canvas.create_oval(x1, y1, x, y, outline=self.current_color, width=self.brush_size)

    def stop_paint(self, event):
        if self.start_x is None:
            return
        x = int(self.canvas.canvasx(event.x))
        y = int(self.canvas.canvasy(event.y))
        x = max(0, min(self.workspace_width - 1, x))
        y = max(0, min(self.workspace_height - 1, y))
        changed = False
        if self.current_tool in ("Line", "Rectangle", "Ellipse"):
            if self.preview_id is not None:
                self.canvas.delete(self.preview_id)
                self.preview_id = None
            self.draw = ImageDraw.Draw(self.image)
            box = (self.start_x, self.start_y, x, y)
            if self.current_tool == "Line":
                self.draw.line(box, fill=self.current_color, width=self.brush_size)
            elif self.current_tool == "Rectangle":
                self.draw.rectangle(box, outline=self.current_color, width=self.brush_size)
            else:
                self.draw.ellipse(box, outline=self.current_color, width=self.brush_size)
            changed = True
        elif self.current_tool in ("Brush", "Eraser"):
            changed = True
        if changed and self.snapshot is not None:
            self.undo_stack.append(self.snapshot)
            if len(self.undo_stack) > self.max_history:
                self.undo_stack.pop(0)
            self.redo_stack.clear()
        self.snapshot = None
        self.start_x = self.start_y = self.last_x = self.last_y = None
        self.display_image()
        self.update_status()

    def cancel_shape(self, event=None):
        if self.start_x is not None and self.snapshot is not None:
            self.image = self.snapshot
            self.snapshot = None
            self.start_x = self.start_y = self.last_x = self.last_y = None
            if self.preview_id is not None:
                self.canvas.delete(self.preview_id)
                self.preview_id = None
            self.display_image()
        return "break"

    def resize_workspace(self):
        try:
            new_width = int(self.width_var.get())
            new_height = int(self.height_var.get())
            if not (1 <= new_width <= 5000 and 1 <= new_height <= 5000):
                raise ValueError
        except ValueError:
            messagebox.showerror("Invalid size", "Workspace dimensions must be between 1 and 5000 pixels.")
            return
        if new_width == self.workspace_width and new_height == self.workspace_height:
            return
        self.save_history()
        new_image = Image.new("RGB", (new_width, new_height), "white")
        offset_x = (new_width - self.workspace_width) // 2
        offset_y = (new_height - self.workspace_height) // 2
        new_image.paste(self.image, (offset_x, offset_y))
        self.image = new_image
        self.workspace_width = new_width
        self.workspace_height = new_height
        self.display_image()
        self.update_status()

    def fill_background(self):
        chosen = colorchooser.askcolor(color=self.current_color, title="Choose background color")
        if chosen and chosen[1]:
            self.save_history()
            self.image.paste(chosen[1], (0, 0, self.workspace_width, self.workspace_height))
            self.display_image()

    def clear_canvas(self):
        if messagebox.askyesno("Clear canvas", "Are you sure you want to clear the canvas?"):
            self.save_history()
            self.image = Image.new("RGB", (self.workspace_width, self.workspace_height), "white")
            self.display_image()
            self.update_status()

    def open_image(self):
        path = filedialog.askopenfilename(
            title="Open image",
            filetypes=[("Image files", "*.png *.jpg *.jpeg *.bmp *.gif"), ("All files", "*.*")]
        )
        if not path:
            return
        try:
            opened = Image.open(path)
            opened = ImageOps.exif_transpose(opened).convert("RGB")
            self.save_history()
            self.image = opened
            self.workspace_width, self.workspace_height = opened.size
            self.width_var.set(str(self.workspace_width))
            self.height_var.set(str(self.workspace_height))
            self.file_path = path
            self.display_image()
            self.update_status()
        except Exception as error:
            messagebox.showerror("Open failed", f"Could not open this image.\n\n{error}")

    def save_image(self):
        path = filedialog.asksaveasfilename(
            title="Save image",
            defaultextension=".png",
            filetypes=[("PNG image", "*.png"), ("JPEG image", "*.jpg *.jpeg")]
        )
        if not path:
            return
        try:
            image_to_save = self.image
            if path.lower().endswith((".jpg", ".jpeg")):
                image_to_save = self.image.convert("RGB")
            image_to_save.save(path)
            self.file_path = path
            self.update_status()
        except Exception as error:
            messagebox.showerror("Save failed", f"Could not save this image.\n\n{error}")

    def update_status(self):
        if hasattr(self, "status_label"):
            self.status_label.configure(
                text=f"Tool: {self.current_tool}    |    Workspace: {self.workspace_width} × {self.workspace_height} px"
            )

    def update_position(self, event):
        if hasattr(self, "position_label"):
            x = int(self.canvas.canvasx(event.x))
            y = int(self.canvas.canvasy(event.y))
            self.position_label.configure(text=f"X: {x}   Y: {y}")

    def undo_shortcut(self, event):
        self.undo()
        return "break"

    def redo_shortcut(self, event):
        self.redo()
        return "break"

    def save_shortcut(self, event):
        self.save_image()
        return "break"

    def open_shortcut(self, event):
        self.open_image()
        return "break"

# Author: Ździsław Dupensztyc
if __name__ == "__main__":
    root = tk.Tk()
    app = Paintira(root)
    root.mainloop()
