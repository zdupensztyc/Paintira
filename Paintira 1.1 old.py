# Author: Ździsław Dupensztyc

import tkinter as tk
from tkinter import ttk, colorchooser, filedialog, messagebox, simpledialog, font as tkfont
from PIL import (
    Image, ImageDraw, ImageTk, ImageOps, ImageColor,
    ImageFilter, ImageEnhance, ImageChops, ImageFont
)
import colorsys
import os
import math
import inspect
import random
import re
import tempfile
import time
import traceback
from functools import lru_cache
from types import SimpleNamespace
APP_VERSION = "1.1"

BG = "#14161b"; WORK = "#1a1c23"; PANEL = "#1e2028"
BAR = "#22242e"; HEADER = "#282b36"; ACCENT = "#7aa2f7"
ACCENT_DARK = "#5c8ae6"; ACCENT_SOFT = "#2b3a5e"
TEXT = "#e9ebf4"; TEXT_DIM = "#9aa0b5"
BORDER = "#0c0d12"; HOVER = "#2e3242"; PRESSED = "#3b5b9e"
INPUT = "#121419"; SELECT_BG = "#313a52"; DANGER = "#f2778a"
SUCCESS = "#7ee2a8"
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
AUTOSAVE_INTERVAL_MS = 120_000  
OVERLAY_CHOP = getattr(ImageChops, "overlay", None)
BLEND_MODES = ["Normal", "Multiply", "Screen", "Overlay",
               "Lighten", "Darken", "Difference", "Add", "Subtract"]
STAMP_TOOLS = ("Brush", "Pencil", "Eraser", "Clone Stamp",
               "Smudge", "Dodge", "Burn", "Blur", "Sharpen",
               "Saturation", "Liquify", "Pinch", "Spray")
SHAPE_TOOLS = ("Line", "Rectangle", "Ellipse", "Rounded Rectangle",
               "Star", "Arrow", "Heart", "Triangle", "Diamond",
               "Hexagon", "Pentagon", "Cross", "Moon", "Speech Bubble")
MULTICLICK_TOOLS = ("Polygon", "Curve")

PAINT_TOOLS = (STAMP_TOOLS + SHAPE_TOOLS + MULTICLICK_TOOLS
               + ("Gradient", "Fill Bucket", "Text"))
STRENGTH_TOOLS = ("Smudge", "Dodge", "Burn", "Blur", "Sharpen",
                  "Saturation", "Liquify", "Pinch", "Spray")
TOOL_HOTKEYS = {
    "v": "Move", "b": "Brush", "e": "Eraser", "p": "Pencil",
    "l": "Line", "r": "Rectangle", "o": "Ellipse", "t": "Text",
    "g": "Gradient", "c": "Clone Stamp", "i": "Eyedropper",
    "z": "Zoom", "h": "Pan", "m": "Rectangle Select",
    "u": "Magic Wand", "y": "Lasso",
    "s": "Spray", "a": "Arrow", "q": "Star", "w": "Polygon",
    "f": "Rounded Rectangle", "k": "Heart",
}
PALETTES = {
    "Material": ["#F44336", "#E91E63", "#9C27B0", "#673AB7", "#3F51B5",
                 "#2196F3", "#03A9F4", "#00BCD4", "#009688", "#4CAF50",
                 "#8BC34A", "#CDDC39", "#FFEB3B", "#FFC107", "#FF9800",
                 "#FF5722"],
    "Pastel": ["#FFB3BA", "#FFDFBA", "#FFFFBA", "#BAFFC9", "#BAE1FF",
               "#D0BAFF", "#F5B3FF", "#FFCFCF", "#C9E4DE", "#F1D1E0"],
    "Neon": ["#FF00FF", "#00FFFF", "#FFFF00", "#39FF14", "#FF4500",
             "#00FF7F", "#FF1493", "#7FFF00", "#00BFFF", "#FFD700"],
    "Nature": ["#2E7D32", "#43A047", "#81C784", "#A5D6A7", "#EF6C00",
               "#FFB74D", "#FFE082", "#6D4C41", "#8D6E63", "#A1887F",
               "#37474F", "#78909C"],
    "Retro": ["#E63946", "#F1FAEE", "#A8DADC", "#457B9D", "#1D3557",
              "#F4A261", "#E76F51", "#2A9D8F", "#264653", "#D62828",
              "#003049", "#6A040F"],
}
FONT_DIRS = [r"C:\Windows\Fonts", "/usr/share/fonts/truetype",
             "/System/Library/Fonts", "/Library/Fonts"]
FONT_PRIORITY = ["Segoe UI", "Arial", "Calibri", "Times New Roman",
                 "Courier New", "Verdana", "Tahoma", "Georgia", "Consolas",
                 "Comic Sans MS", "Impact", "Cambria", "Trebuchet MS",
                 "Garamond", "Palatino Linotype", "Lucida Console"]
def _font_dirs_deep():
    """FONT_DIRS plus one level of subdirs (Linux keeps families in
    per-family folders like /usr/share/fonts/truetype/dejavu)."""
    out = []
    for d in FONT_DIRS:
        if not os.path.isdir(d):
            continue
        out.append(d)
        try:
            for sub in os.listdir(d):
                sd = os.path.join(d, sub)
                if os.path.isdir(sd):
                    out.append(sd)
        except OSError:
            pass
    return out
@lru_cache(maxsize=1)
def list_available_fonts():
    """Scan the system font directories once and cache the result —
    the Text tool used to walk the font folders on every tool switch."""
    found = []
    for d in _font_dirs_deep():
        try:
            entries = os.listdir(d)
        except OSError:
            continue
        for fn in entries:
            low = fn.lower()
            if not low.endswith((".ttf", ".ttc")):
                continue
            core = os.path.splitext(fn)[0]
            fam = re.sub(r"(?i)(bold|bd|italic|it|light|semibold|regular|black|thin|medium|extrabold|oblique)", "", core)
            fam = fam.strip(" _-")
            if fam and fam not in found:
                found.append(fam)
    out = list(FONT_PRIORITY)
    for f in found:
        if f not in out:
            out.append(f)
    return out
@lru_cache(maxsize=512)
def font_file_for(family, bold=False, italic=False):
    fam = family.lower().replace(" ", "")
    targets = [fam]
    if bold and italic:
        targets.insert(0, fam + "bi")
    elif bold:
        targets.insert(0, fam + "b")
    elif italic:
        targets.insert(0, fam + "i")
    targets += [fam + "bold", fam + "italic", fam + "bd", fam + "it"]
    for d in _font_dirs_deep():
        if not os.path.isdir(d):
            continue
        try:
            files = os.listdir(d)
        except OSError:
            continue
        by = {os.path.splitext(f.lower())[0].replace(" ", ""): f for f in files
              if f.lower().endswith((".ttf", ".ttc"))}
        for t in targets:
            if t in by:
                return os.path.join(d, by[t])
    return None
class LazyLayerImage:
    """Copy-on-write proxy for PIL images.
    History snapshots keep referencing the same buffer until someone
    actually mutates the image, replacing the old habit of duplicating
    every layer (several MB each) after each brush stroke.
    IMPORTANT: drawing must go through ``_detach()`` (see
    ``Paintira.active_image``), never through ``ImageDraw.Draw(proxy)``
    directly, because Draw would bypass the copy and mutate the shared
    buffer.
    """
    __slots__ = ("_image", "_copied")
    def __init__(self, image):
        self._image = image
        self._copied = False
    def __getattr__(self, name):
        return getattr(self._image, name)
    def _detach(self):
        if not self._copied:
            self._image = self._image.copy()
            self._copied = True
        return self._image
    def unwrap(self):
        return self._image
    def raw_eq(self, other):
        return self._image is other
   
    def paste(self, *args, **kwargs):
        self._detach().paste(*args, **kwargs)
    def putalpha(self, *args, **kwargs):
        self._detach().putalpha(*args, **kwargs)
    def alpha_composite(self, *args, **kwargs):
        self._detach().alpha_composite(*args, **kwargs)
    def resize(self, *args, **kwargs):
        out = self._image.resize(*args, **kwargs)
        self._image = out
        self._copied = True
        return out
    def point(self, *args, **kwargs):
        out = self._image.point(*args, **kwargs)
        self._image = out
        self._copied = True
        return out
    def convert(self, *args, **kwargs):
      
        return self._image.convert(*args, **kwargs)
def union_boxes(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return (min(a[0], b[0]), min(a[1], b[1]),
            max(a[2], b[2]), max(a[3], b[3]))
def star_polygon(cx, cy, outer, inner, n=5):
    pts = []
    for i in range(2 * n):
        r = outer if i % 2 == 0 else inner
        ang = math.pi / 2 + i * math.pi / n
        pts.append((cx + r * math.cos(ang), cy - r * math.sin(ang)))
    return pts
def heart_polygon(cx, cy, size):
    pts = []
    for i in range(64):
        t = i / 63 * math.tau
        x = 16 * math.sin(t) ** 3
        y = (13 * math.cos(t) - 5 * math.cos(2 * t)
             - 2 * math.cos(3 * t) - math.cos(4 * t))
        pts.append((cx + x * size / 16.0, cy - y * size / 16.0))
    return pts
def arrow_head(x0, y0, x1, y1, size):
    ang = math.atan2(y1 - y0, x1 - x0)
    a = ang + math.pi * (5 / 6)
    b = ang - math.pi * (5 / 6)
    return [(x1, y1),
            (x1 + size * math.cos(a), y1 + size * math.sin(a)),
            (x1 + size * math.cos(b), y1 + size * math.sin(b))]
def catmull_rom(p0, p1, p2, p3, t):
    """Catmull-Rom spline point between p1 (t=0) and p2 (t=1). Passing
    duplicate points as p0/p3 clamps the ends naturally, which is how
    strokes are started and finished."""
    t2 = t * t
    t3 = t2 * t
    return (
        0.5 * ((2 * p1[0]) + (-p0[0] + p2[0]) * t
               + (2 * p0[0] - 5 * p1[0] + 4 * p2[0] - p3[0]) * t2
               + (-p0[0] + 3 * p1[0] - 3 * p2[0] + p3[0]) * t3),
        0.5 * ((2 * p1[1]) + (-p0[1] + p2[1]) * t
               + (2 * p0[1] - 5 * p1[1] + 4 * p2[1] - p3[1]) * t2
               + (-p0[1] + 3 * p1[1] - 3 * p2[1] + p3[1]) * t3))
def regular_polygon(cx, cy, r, n=6, rotation=-math.pi / 2):
    """Regular n-gon (flat-top by default: first vertex points up)."""
    return [(cx + r * math.cos(rotation + i * math.tau / n),
             cy + r * math.sin(rotation + i * math.tau / n))
            for i in range(n)]
def diamond_points(cx, cy, rx, ry):
    return [(cx, cy - ry), (cx + rx, cy), (cx, cy + ry), (cx - rx, cy)]
def cross_points(cx, cy, half, thick):
    """Twelve-point plus/cross polygon centered on (cx, cy)."""
    t = thick / 2.0
    return [(cx - t, cy - half), (cx + t, cy - half),
            (cx + t, cy - t), (cx + half, cy - t),
            (cx + half, cy + t), (cx + t, cy + t),
            (cx + t, cy + half), (cx - t, cy + half),
            (cx - t, cy + t), (cx - half, cy + t),
            (cx - half, cy - t), (cx - t, cy - t)]
def quadratic_bezier_points(p0, p1, p2, n=48):
    pts = []
    for i in range(n + 1):
        t = i / n
        x = (1 - t) ** 2 * p0[0] + 2 * (1 - t) * t * p1[0] + t * t * p2[0]
        y = (1 - t) ** 2 * p0[1] + 2 * (1 - t) * t * p1[1] + t * t * p2[1]
        pts.append((x, y))
    return pts
def make_gradient_l(kind, n=128):
    im = Image.new("L", (n, n), 0)
    px = im.load()
    c = (n - 1) / 2
    for y in range(n):
        for x in range(n):
            dx, dy = x - c, y - c
            if kind == "Conical":
                v = int((math.atan2(dy, dx) / math.tau) % 1.0 * 255)
            elif kind == "Diamond":
                v = int(min(1.0, (abs(dx) + abs(dy)) / (n / 2)) * 255)
            else:
                v = int(min(1.0, math.hypot(dx, dy) / (n / 2)) * 255)
            px[x, y] = v
    return im
class ScrollableFrame(tk.Frame):
    def __init__(self, parent, bg=PANEL):
        super().__init__(parent, bg=bg)
        self.canvas = tk.Canvas(self, bg=bg, highlightthickness=0)
        self.scrollbar = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
        self.inner = tk.Frame(self.canvas, bg=bg)
        self._win_id = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.inner.bind("<Configure>",
                        lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<Configure>", self._sync_inner_width)
        self.canvas.configure(yscrollcommand=self.scrollbar.set)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.scrollbar.pack(side="right", fill="y")
        self.canvas.bind("<MouseWheel>", self._on_mousewheel)
        self.canvas.bind("<Button-4>", self._on_mousewheel)
        self.canvas.bind("<Button-5>", self._on_mousewheel)
    def _sync_inner_width(self, event=None):
        try:
            w = self.canvas.winfo_width()
            if w > 1:
                self.canvas.itemconfigure(self._win_id, width=w)
        except tk.TclError:
            pass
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
# ---- vector tool icons -----------------------------------------------------
# Emoji glyphs render as empty boxes wherever the user's fonts lack them
# (the 1.x toolbar showed a row of tofu). These icons are drawn with PIL
# at 2x and downsampled, so they look identical on every OS.
ICON_EDGE = "#c9cede"
def draw_icon(kind, size=20, color=ICON_EDGE):
    """Render a small line-art icon; returns an RGBA PIL image."""
    S = 40
    img = Image.new("RGBA", (S, S), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    def L(pts, w=2):
        d.line(pts, fill=color, width=w, joint="curve")
    def R(box, w=2):
        d.rectangle(box, outline=color, width=w)
    def E(box, w=2, fill=None):
        d.ellipse(box, outline=color, width=w, fill=fill)
    def P(pts, w=2, fill=None):
        try:
            d.polygon(pts, outline=color, width=w, fill=fill)
        except TypeError:
            d.polygon(pts, outline=color, fill=fill)
    def A(box, a0, a1, w=2):
        d.arc(box, a0, a1, fill=color, width=w)
    def DOT(box):
        d.ellipse(box, fill=color)
    drawers = {
        # ---- main toolbar -------------------------------------------------
        "new":      lambda: (P([(12, 6), (24, 6), (30, 12), (30, 34), (12, 34)], 2),
                             L([(24, 6), (24, 12), (30, 12)], 2),
                             L([(16, 18), (26, 18)], 2), L([(16, 23), (26, 23)], 2),
                             L([(16, 28), (26, 28)], 2)),
        "open":     lambda: (P([(7, 12), (16, 12), (19, 16), (33, 16), (33, 30), (7, 30)], 2),
                             L([(19, 16), (16, 22)], 2)),
        "save":     lambda: (R((8, 8, 32, 32), 2), R((13, 8, 27, 15), 2),
                             R((13, 21, 27, 32), 2), L([(22, 9), (22, 14)], 2)),
        "cut":      lambda: (L([(13, 8), (27, 28)], 2), L([(27, 8), (13, 28)], 2),
                             E((8, 27, 15, 34), 2), E((25, 27, 32, 34), 2)),
        "copy":     lambda: (R((8, 8, 23, 23), 2), R((16, 16, 31, 31), 2)),
        "paste":    lambda: (R((10, 9, 30, 33), 2), R((16, 6, 24, 11), 2),
                             L([(14, 16), (26, 16)], 2), L([(14, 21), (26, 21)], 2),
                             L([(14, 26), (22, 26)], 2)),
        "undo":     lambda: (A((9, 12, 31, 30), 100, 355, 2),
                             P([(9, 6), (9, 17), (17, 12)], 2, color)),
        "redo":     lambda: (A((9, 12, 31, 30), 5, 260, 2),
                             P([(31, 6), (31, 17), (23, 12)], 2, color)),
        "sel_all":  lambda: (L([(8, 14), (8, 8), (14, 8)], 2), L([(26, 8), (32, 8), (32, 14)], 2),
                             L([(32, 26), (32, 32), (26, 32)], 2), L([(14, 32), (8, 32), (8, 26)], 2),
                             DOT((17, 17, 23, 23))),
        "deselect": lambda: (R((8, 10, 32, 30), 2), L([(10, 28), (30, 12)], 2)),
        "rot_ccw":  lambda: (A((10, 10, 32, 32), 30, 260, 2),
                             P([(10, 5), (10, 16), (18, 10)], 2, color)),
        "rot_cw":   lambda: (A((8, 10, 30, 32), 280, 150, 2),
                             P([(30, 5), (30, 16), (22, 10)], 2, color)),
        "flip_h":   lambda: (L([(20, 6), (20, 34)], 2),
                             P([(15, 12), (15, 28), (5, 20)], 2, color),
                             P([(25, 12), (25, 28), (35, 20)], 2, color)),
        # ---- tool strip ----------------------------------------------------
        "Pencil":           lambda: (L([(11, 29), (24, 16)], 2),
                                     P([(24, 16), (29, 11), (31, 13), (26, 18)], 2, color),
                                     L([(11, 29), (10, 31), (12, 30)], 2)),
        "Brush":            lambda: (L([(12, 9), (23, 22)], 2),
                                     P([(21, 22), (29, 26), (26, 32), (19, 27)], 2, color)),
        "Eraser":           lambda: (P([(8, 25), (19, 14), (31, 26), (20, 37)], 2),
                                     L([(15, 20), (26, 31)], 2)),
        "Clone Stamp":      lambda: (R((7, 7, 19, 19), 2), R((17, 17, 32, 32), 2)),
        "Smudge":           lambda: (A((8, 6, 32, 18), 200, 340, 2),
                                     A((8, 15, 32, 27), 200, 340, 2),
                                     A((8, 24, 32, 36), 200, 340, 2)),
        "Dodge":            lambda: (E((12, 12, 28, 28), 2),
                                     L([(20, 4), (20, 9)], 2), L([(20, 31), (20, 36)], 2),
                                     L([(4, 20), (9, 20)], 2), L([(31, 20), (36, 20)], 2)),
        "Burn":             lambda: (E((12, 12, 28, 28), 2),
                                     d.pieslice((12, 12, 28, 28), 0, 180, fill=color)),
        "Blur":             lambda: (DOT((10, 10, 14, 14)), DOT((18, 8, 22, 12)),
                                     DOT((26, 10, 30, 14)), DOT((8, 18, 12, 22)),
                                     DOT((18, 18, 22, 22)), DOT((28, 18, 32, 22)),
                                     DOT((10, 26, 14, 30)), DOT((18, 28, 22, 32)),
                                     DOT((26, 26, 30, 30))),
        "Sharpen":          lambda: P([(20, 5), (24, 16), (35, 20), (24, 24),
                                       (20, 35), (16, 24), (5, 20), (16, 16)], 2),
        "Saturation":       lambda: (E((11, 11, 29, 29), 2),
                                     d.pieslice((11, 11, 29, 29), 270, 90, fill=color)),
        "Spray":            lambda: (R((13, 16, 25, 34), 2), R((16, 10, 22, 16), 2),
                                     DOT((28, 8, 31, 11)), DOT((32, 14, 35, 17)),
                                     DOT((30, 20, 33, 23))),
        "Gradient":         lambda: (R((10, 7, 30, 33), 2), L([(12, 13), (28, 13)], 2),
                                     L([(12, 20), (28, 20)], 2), L([(12, 27), (28, 27)], 2)),
        "Line":             lambda: L([(8, 32), (32, 8)], 3),
        "Rectangle":        lambda: R((8, 10, 32, 30), 2),
        "Ellipse":          lambda: E((8, 10, 32, 30), 2),
        "Rounded Rectangle": lambda: d.rounded_rectangle((8, 10, 32, 30), radius=6,
                                                          outline=color, width=2),
        "Triangle":         lambda: P([(20, 8), (33, 32), (7, 32)], 2),
        "Diamond":          lambda: P([(20, 6), (34, 20), (20, 34), (6, 20)], 2),
        "Hexagon":          lambda: P([(26, 7), (33, 20), (26, 33), (14, 33),
                                       (7, 20), (14, 7)], 2),
        "Cross":            lambda: (L([(20, 8), (20, 32)], 4), L([(8, 20), (32, 20)], 4)),
        "Star":             lambda: P([(20, 6), (24, 15), (34, 16), (27, 23),
                                       (29, 33), (20, 28), (11, 33), (13, 23),
                                       (6, 16), (16, 15)], 2),
        "Arrow":            lambda: (L([(8, 32), (29, 11)], 3),
                                     L([(29, 11), (21, 12)], 3), L([(29, 11), (28, 19)], 3)),
        "Heart":            lambda: L(heart_polygon(20, 20, 11), 2),
        "Polygon":          lambda: P([(20, 6), (33, 15), (28, 31), (12, 31), (7, 15)], 2),
        "Curve":            lambda: L([(6, 32), (14, 8), (34, 20)], 2),
        "Text":             lambda: (L([(11, 8), (29, 8)], 3), L([(20, 8), (20, 32)], 3)),
        "Fill Bucket":      lambda: (P([(10, 17), (28, 17), (24, 33), (14, 33)], 2),
                                     A((12, 6, 26, 20), 180, 320, 2),
                                     DOT((32, 10, 36, 14))),
        "Move":             lambda: (L([(20, 8), (20, 32)], 2), L([(8, 20), (32, 20)], 2),
                                     P([(20, 3), (24, 10), (16, 10)], 2, color),
                                     P([(20, 37), (24, 30), (16, 30)], 2, color),
                                     P([(3, 20), (10, 16), (10, 24)], 2, color),
                                     P([(37, 20), (30, 16), (30, 24)], 2, color)),
        "Crop":             lambda: (L([(13, 6), (13, 27), (34, 27)], 2),
                                     L([(6, 13), (27, 13), (27, 34)], 2)),
        "Eyedropper":       lambda: (L([(12, 28), (26, 14)], 2),
                                     E((24, 8, 32, 16), 2),
                                     P([(8, 32), (12, 24), (16, 28)], 2, color)),
        "Pan":              lambda: (L([(11, 11), (29, 29)], 2), L([(29, 11), (11, 29)], 2),
                                     DOT((17, 17, 23, 23))),
        "Zoom":             lambda: (E((7, 7, 25, 25), 2), L([(23, 23), (33, 33)], 3),
                                     L([(12, 16), (20, 16)], 2), L([(16, 12), (16, 20)], 2)),
        "chevron_down":     lambda: L([(13, 16), (20, 24), (27, 16)], 3),
        "eye":              lambda: (E((6, 12, 34, 28), 2), DOT((15, 15, 25, 25))),
        "eye_off":          lambda: (E((6, 12, 34, 28), 2), L([(8, 33), (32, 7)], 2)),
        "Liquify":          lambda: (A((8, 8, 32, 32), 120, 300, 2),
                                     A((12, 12, 28, 28), 300, 120, 2),
                                     P([(30, 10), (35, 14), (29, 17)], 2, color)),
        "Pinch":            lambda: (L([(20, 8), (20, 14)], 2), L([(20, 26), (20, 32)], 2),
                                     L([(8, 20), (14, 20)], 2), L([(26, 20), (32, 20)], 2),
                                     P([(20, 3), (23, 9), (17, 9)], 2, color),
                                     P([(20, 37), (23, 31), (17, 31)], 2, color),
                                     P([(3, 20), (9, 23), (9, 17)], 2, color),
                                     P([(37, 20), (31, 23), (31, 17)], 2, color)),
        "Pentagon":         lambda: P([(20, 6), (33, 15), (28, 31), (12, 31), (7, 15)], 2),
        "Moon":             lambda: (d.ellipse((9, 7, 31, 33), fill=color),
                                     d.ellipse((16, 9, 34, 29), fill=(0, 0, 0, 0))),
        "Speech Bubble":    lambda: (d.rounded_rectangle((7, 8, 33, 27), radius=6,
                                                          outline=color, width=2),
                                     P([(13, 27), (17, 34), (21, 27)], 2, color)),
        "Rectangle Select": lambda: (L([(8, 12), (8, 8), (12, 8)], 2),
                                     L([(28, 8), (32, 8), (32, 12)], 2),
                                     L([(32, 28), (32, 32), (28, 32)], 2),
                                     L([(12, 32), (8, 32), (8, 28)], 2),
                                     L([(14, 20), (26, 20)], 1)),
        "Ellipse Select":   lambda: (A((8, 10, 32, 30), 350, 80, 2),
                                     A((8, 10, 32, 30), 80, 170, 2),
                                     A((8, 10, 32, 30), 170, 260, 2),
                                     A((8, 10, 32, 30), 260, 350, 2)),
        "Lasso":            lambda: (A((8, 6, 30, 26), 20, 320, 2),
                                     L([(26, 24), (31, 34)], 2)),
        "Magic Wand":       lambda: (L([(13, 27), (25, 15)], 3),
                                     L([(28, 5), (28, 13)], 2), L([(24, 9), (32, 9)], 2),
                                     L([(8, 8), (12, 12)], 2), L([(8, 12), (12, 8)], 2)),
    }
    fn = drawers.get(kind)
    if fn:
        fn()
    return img.resize((size, size), RESAMPLE_LANCZOS)
class Paintira:
    def __init__(self, root):
        self.root = root
        self.root.title(f"Untitled — Paintira {APP_VERSION}")
        self.root.geometry("1600x1000")
        self.root.minsize(1200, 800)
        self.root.configure(bg=BG)
        self.workspace_width = 1000
        self.workspace_height = 700
        self.zoom = 1.0
        self.file_path = None
        self._dirty = False
        self.recent_files = []
        self._autosave_timer = None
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
        self._history_bytes = 0
        self._history_rev = 0
        self._history_mb_rev = -1
        self._fps = 0.0
        self._fps_ticks = 0
        self._fps_window_start = time.monotonic()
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
        # smooth stroke engine: rolling spline context + live pointer poll
        self._cr_tail = None
        self._pointer_poll = None
        # zoom smoothness: NEAREST preview while the wheel spins
        self._zoom_preview = False
        self._zoom_hq_job = None
        self._alpha_mask_cache = {}
        self._mc_snapshot = None
        self._mc_layer = None
        self._mc_points = None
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
        self._tooltip_timer = None
        self._tooltip_pending_text = ""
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
        self._tile_ids = []
        # canvas item id -> PhotoImage; keeps every image a canvas item
        # displays alive (GC of a referenced photo blanks the tile)
        self._tile_photos = {}
        self._tiled_display = False
        self.recent_colors = []
        self.recent_swatches = []
        self._collapsed = set()
        self._section_bodies = {}
        self.brush_preview = None
        self.info_text_var = tk.StringVar(value="")
        self.hist_window = None
        # --- text tool (MS Paint style) -----------------------------------
        self.text_editing = False
        self.text_widget = None
        self.text_win_id = None
        self.text_box = None
        self.text_dragging = False
        self._committing_text = False
        self.text_family_var = tk.StringVar(value="Segoe UI")
        self.text_bold_var = tk.BooleanVar(value=False)
        self.text_italic_var = tk.BooleanVar(value=False)
        self.text_underline_var = tk.BooleanVar(value=False)
        self.text_strike_var = tk.BooleanVar(value=False)
        self.text_transparent_var = tk.BooleanVar(value=True)
        self.text_bg_var = tk.StringVar(value="#FFFFFF")
        self.text_style_buttons = {}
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
        self.font_size_var = tk.IntVar(value=24)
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
        self.autosave_var = tk.BooleanVar(value=False)
        self.perf_info_var = tk.StringVar(value="")
        self.brush_shape_var = tk.StringVar(value="Round")
        self.smooth_var = tk.IntVar(value=0)
        self.smooth_label_var = tk.StringVar(value="0%")
        self.symmetry_var = tk.StringVar(value="None")
        self.jitter_size_var = tk.IntVar(value=0)
        self.jitter_size_label_var = tk.StringVar(value="0%")
        self.jitter_opacity_var = tk.IntVar(value=0)
        self.jitter_opacity_label_var = tk.StringVar(value="0%")
        self.feather_var = tk.IntVar(value=0)
        self.antialias_var = tk.BooleanVar(value=True)
        self.copy_merged_var = tk.BooleanVar(value=False)
        self.paste_at_cursor_var = tk.BooleanVar(value=False)
        self.paste_new_layer_var = tk.BooleanVar(value=False)
        self.layer_opacity_var = tk.IntVar(value=100)
        self.layer_opacity_label_var = tk.StringVar(value="100%")
        self.layer_mode_var = tk.StringVar(value="Normal")
        self.show_rulers_var = tk.BooleanVar(value=False)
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
        self.jitter_size_var.trace_add("write", lambda *a: self.jitter_size_label_var.set(f"{self.jitter_size_var.get()}%"))
        self.jitter_opacity_var.trace_add("write", lambda *a: self.jitter_opacity_label_var.set(f"{self.jitter_opacity_var.get()}%"))
        self.size_var.trace_add("write", lambda *a: self.update_brush_from_var())
        self.size_var.trace_add("write", lambda *a: self.update_brush_preview())
        self.hardness_var.trace_add("write", lambda *a: self.update_brush_preview())
        self.brush_shape_var.trace_add("write", lambda *a: self.update_brush_preview())
        self.push_recent(self.current_color)
        self.push_recent(self.secondary_color)
        self.layers.append(self.make_layer("Background", opaque=True))
        self.layers.append(self.make_layer("Layer 1"))
        self.active_layer = 1
        # frozen copy of the starting document: lets the History panel
        # jump back to "New Image" (row 0) instead of the first edit
        self.initial_state = self.capture_state(light=False)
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
                "mode": mode if mode in BLEND_MODES else "Normal",
                "locked": False, "alpha_lock": False}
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
        # Copy-on-write, history-aware: replace live layer buffers that
        # are still referenced by undo/redo states with fresh copies so
        # in-place edits cannot corrupt history. Buffers owned solely
        # by the canvas are left alone (no copy = no stutter).
        shared = self._history_shared_ids()
        if not shared:
            return
        for layer in self.layers:
            if id(layer["image"]) in shared:
                layer["image"] = layer["image"].copy()
    def _history_shared_ids(self):
        ids = set()
        for state in self.undo_stack + self.redo_stack:
            for l in state["layers"]:
                image = l["image"]
                ids.add(id(image.unwrap() if isinstance(image, LazyLayerImage)
                           else image))
        return ids
    def _refresh_history_ids(self):
        self._history_ids = self._history_shared_ids()
    def active_layer_locked(self):
        return bool(self.layers[self.active_layer].get("locked", False))
    def setup_style(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure(".", background=PANEL, foreground=TEXT, font=("Segoe UI", 9))
        style.configure("TFrame", background=PANEL)
        style.configure("TLabel", background=PANEL, foreground=TEXT)
        style.configure("TButton", background=HEADER, foreground=TEXT,
                        padding=(10, 5), borderwidth=0, focuscolor=PANEL)
        style.map("TButton",
                  background=[("!disabled", HEADER),
                              ("active", ACCENT),
                              ("pressed", ACCENT_DARK)],
                  foreground=[("!disabled", TEXT), ("active", "#ffffff"),
                              ("pressed", "#ffffff")])
        # darker inset fields read as "input" on the flat panels
        style.configure("TEntry", fieldbackground=INPUT, foreground=TEXT,
                        insertcolor=TEXT, padding=4,
                        lightcolor=BORDER, darkcolor=BORDER,
                        bordercolor=BORDER, relief="flat")
        style.map("TEntry", lightcolor=[("focus", ACCENT_DARK)],
                  bordercolor=[("focus", ACCENT_DARK)])
        style.configure("TSpinbox", fieldbackground=INPUT, foreground=TEXT,
                        arrowcolor=TEXT, padding=2, bordercolor=BORDER,
                        lightcolor=BORDER, darkcolor=BORDER, relief="flat",
                        background=HEADER)
        style.map("TSpinbox", arrowcolor=[("active", ACCENT)])
        style.configure("TCombobox", fieldbackground=INPUT, foreground=TEXT,
                        arrowcolor=TEXT, bordercolor=BORDER,
                        lightcolor=BORDER, darkcolor=BORDER, relief="flat")
        style.map("TCombobox",
                  fieldbackground=[("readonly", INPUT)],
                  foreground=[("readonly", TEXT)],
                  arrowcolor=[("active", ACCENT)])
        self.root.option_add("*TCombobox*Listbox.background", INPUT)
        self.root.option_add("*TCombobox*Listbox.foreground", TEXT)
        self.root.option_add("*TCombobox*Listbox.selectBackground", ACCENT)
        self.root.option_add("*TCombobox*Listbox.selectForeground", "#ffffff")
        self.root.option_add("*TCombobox*Listbox.font", ("Segoe UI", 9))
        style.configure("TScrollbar", background="#343949", troughcolor=INPUT,
                        bordercolor=INPUT, arrowcolor=TEXT_DIM, gripcount=0)
        style.map("TScrollbar", background=[("active", "#4a5164")])
        style.configure("TScale", background=PANEL, troughcolor=INPUT)
        style.configure("TCheckbutton", background=PANEL, foreground=TEXT, focuscolor=PANEL)
        style.map("TCheckbutton", background=[("active", PANEL)])
        style.configure("TNotebook", background=PANEL, borderwidth=0)
        style.configure("TNotebook.Tab", background=BAR, foreground=TEXT_DIM,
                        padding=(10, 5), borderwidth=0)
        style.map("TNotebook.Tab",
                  background=[("selected", PANEL)],
                  foreground=[("selected", ACCENT)])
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
        hdr = tk.Frame(parent, bg=HEADER, height=28)
        hdr.pack(fill="x")
        hdr.pack_propagate(False)
        tk.Frame(hdr, bg=ACCENT, width=3).pack(side="left", fill="y")
        arrow = tk.Label(hdr, text="–", bg=HEADER, fg=TEXT_DIM,
                         font=("Segoe UI", 9, "bold"))
        arrow.pack(side="right", padx=(0, 10))
        lbl = tk.Label(hdr, text=text, bg=HEADER, fg=TEXT,
                       font=("Segoe UI", 9, "bold"))
        lbl.pack(side="left", padx=(10, 4))
        body = tk.Frame(parent, bg=PANEL)
        body.pack(fill="x")
        key = text
        def toggle(e=None):
            if key in self._collapsed:
                self._collapsed.discard(key)
                body.pack(fill="x")
                arrow.configure(text="–")
            else:
                self._collapsed.add(key)
                body.pack_forget()
                arrow.configure(text="+")
        for w in (hdr, lbl, arrow):
            w.bind("<Button-1>", toggle)
        self._section_bodies[key] = body
        return body
    def create_tooltip(self, widget, text):
        # One shared toplevel + show-delay: the old per-widget
        # create/destroy on every <Enter> flickered and cost Tk calls
        # on every hover during painting.
        def schedule(event):
            self._tooltip_pending_text = text
            if self.tooltip_window:
                self._hide_tooltip()
            if self._tooltip_timer is None:
                self._tooltip_timer = self.root.after(450, _show)
        def _show():
            self._tooltip_timer = None
            txt = self._tooltip_pending_text
            if not txt:
                return
            x = widget.winfo_rootx() + 24
            y = widget.winfo_rooty() + widget.winfo_height() + 5
            if self.tooltip_window:
                self._hide_tooltip()
            tw = tk.Toplevel(widget)
            tw.wm_overrideredirect(True)
            tw.wm_geometry(f"+{x}+{y}")
            tk.Label(tw, text=txt, background="#101218", relief="solid",
                     borderwidth=1, font=("Segoe UI", 9), fg="#dfe3ee",
                     highlightbackground=ACCENT_DARK,
                     padx=8, pady=4).pack()
            self.tooltip_window = tw
        def _hide_tooltip():
            if self._tooltip_timer is not None:
                try:
                    self.root.after_cancel(self._tooltip_timer)
                except (ValueError, tk.TclError):
                    pass
                self._tooltip_timer = None
            self._tooltip_pending_text = ""
            if self.tooltip_window:
                self.tooltip_window.destroy()
                self.tooltip_window = None
        widget.bind("<Enter>", schedule)
        widget.bind("<Leave>", lambda e: _hide_tooltip())
        widget.bind("<Button-1>", lambda e: _hide_tooltip(), add="+")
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
        m.add_command(label="New Image...", accelerator="Ctrl+N",
                      command=self.new_image_dialog)
        m.add_command(label="New 1000 x 700", command=self.clear_all_layers)
        m.add_command(label="Open...", accelerator="Ctrl+O", command=self.open_image)
        m.add_command(label="Import as Layer...", command=self.import_as_layer)
        if self.recent_files:
            recent_menu = tk.Menu(m, tearoff=0, bg=PANEL, fg=TEXT,
                                  activebackground=ACCENT, activeforeground="white")
            for idx, path in enumerate(self.recent_files[:8], 1):
                recent_menu.add_command(
                    label=f"{idx}. {os.path.basename(path)}",
                    command=lambda p=path: self.open_recent(p))
            m.add_cascade(label="Open Recent", menu=recent_menu)
        m.add_command(label="Save", accelerator="Ctrl+S", command=self.quick_save)
        m.add_command(label="Save As...", accelerator="Ctrl+Shift+S", command=self.save_image)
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
        m.add_command(label="Export All Layers as PNG...", command=self.export_all_layers)
        m.add_separator()
        m.add_command(label="Image Info", accelerator="Ctrl+I", command=self.show_image_info)
        m.add_command(label="Histogram...", command=self.show_histogram)
        m.add_separator()
        m.add_command(label="Exit", command=self.confirm_exit)
        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="Edit", menu=m)
        m.add_command(label="Undo", accelerator="Ctrl+Z", command=self.undo)
        m.add_command(label="Redo", accelerator="Ctrl+Y", command=self.redo)
        m.add_separator()
        m.add_command(label="Cut", accelerator="Ctrl+X", command=self.cut_selection)
        m.add_command(label="Copy", accelerator="Ctrl+C", command=self.copy_selection)
        m.add_command(label="Copy Merged", accelerator="Ctrl+Shift+C", command=self.copy_merged_shortcut)
        m.add_command(label="Paste", accelerator="Ctrl+V", command=self.paste_selection)
        m.add_command(label="Paste at Cursor", accelerator="Ctrl+Shift+V", command=self.paste_at_cursor_shortcut)
        m.add_separator()
        m.add_command(label="Select All", accelerator="Ctrl+A", command=self.select_all)
        m.add_command(label="Deselect", accelerator="Ctrl+D", command=self.clear_selection)
        m.add_command(label="Clear Selection", accelerator="Delete", command=self.delete_selection)
        m.add_command(label="Clear Layer", command=self.clear_active_layer)
        m.add_separator()
        m.add_command(label="Stroke Selection...", command=self.stroke_selection)
        m.add_separator()
        m.add_command(label="Move Layer Left 1px", command=lambda: self.nudge_move_direct(-1, 0))
        m.add_command(label="Move Layer Right 1px", command=lambda: self.nudge_move_direct(1, 0))
        m.add_command(label="Move Layer Up 1px", command=lambda: self.nudge_move_direct(0, -1))
        m.add_command(label="Move Layer Down 1px", command=lambda: self.nudge_move_direct(0, 1))
        m.add_separator()
        m.add_command(label="Lock / Unlock Layer", command=self.toggle_layer_lock)
        m.add_command(label="Alpha Lock / Unlock Layer", command=lambda: self.toggle_alpha_lock(self.active_layer))
        m.add_separator()
        for label, kind in [("Expand Selection", "Expand"), ("Shrink Selection", "Shrink"),
                            ("Invert Selection", "Invert"), ("Feather Selection", "Feather"),
                            ("Border Selection...", "Border"), ("Select Opaque Pixels", "Opaque")]:
            m.add_command(label=label, command=lambda k=kind: self.modify_selection(k))
        m.add_separator()
        m.add_command(label="Rotate Selection 90° CW", command=lambda: self.transform_selection_content("Rotate 90 CW"))
        m.add_command(label="Rotate Selection 90° CCW", command=lambda: self.transform_selection_content("Rotate 90 CCW"))
        m.add_command(label="Flip Selection Horizontal", command=lambda: self.transform_selection_content("Flip Horizontal"))
        m.add_command(label="Flip Selection Vertical", command=lambda: self.transform_selection_content("Flip Vertical"))
        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="View", menu=m)
        m.add_command(label="Fit to Window", accelerator="Ctrl+0", command=self.fit_workspace)
        m.add_command(label="100%", accelerator="Ctrl+1", command=lambda: self.set_zoom(1.0))
        m.add_command(label="200%", accelerator="Ctrl+2", command=lambda: self.set_zoom(2.0))
        m.add_command(label="400%", accelerator="Ctrl+4", command=lambda: self.set_zoom(4.0))
        m.add_command(label="Zoom In", accelerator="Ctrl++", command=lambda: self.set_zoom(self.zoom * 1.2))
        m.add_command(label="Zoom Out", accelerator="Ctrl+-", command=lambda: self.set_zoom(self.zoom / 1.2))
        m.add_separator()
        m.add_checkbutton(label="Show Grid", variable=self.show_grid_var,
                          command=self.draw_grid_overlay)
        m.add_command(label="Grid Size...", command=self.ask_grid_size)
        m.add_separator()
        m.add_checkbutton(label="Show Rulers", variable=self.show_rulers_var,
                          command=self.toggle_rulers)
        m.add_command(label="Fullscreen", accelerator="F11", command=self.toggle_fullscreen)
        m.add_command(label="Hide Side Panels", accelerator="F9", command=self.toggle_panels)
        m.add_separator()
        m.add_command(label="Rebuild Display", accelerator="F5", command=self.apply_performance_settings)
        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="Image", menu=m)
        m.add_command(label="Resize Canvas...", command=self.resize_workspace)
        m.add_command(label="Trim to Content", command=self.trim_to_content)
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
                           ("Delete Layer", self.delete_layer),
                           ("Lock / Unlock Layer", self.toggle_layer_lock),
                           ("Alpha Lock / Unlock Layer", lambda: self.toggle_alpha_lock(self.active_layer))]:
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
            ("Vibrance", "Vibrance"),
            ("Channel Mixer...", "Channel Mixer"),
            ("Gradient Map", "Gradient Map"),
            ("Auto Contrast", "Auto Contrast"), ("Equalize", "Equalize"),
            ("Grayscale", "Grayscale"), ("Invert Colors", "Invert"),
            ("Sepia", "Sepia"), ("Posterize...", "Posterize"),
            ("Solarize...", "Solarize"), ("Hue Rotate...", "Hue Rotate"),
            ("Temperature...", "Temperature"), ("Vignette...", "Vignette"),
            ("Noise...", "Noise"), ("Colorize...", "Colorize"),
            ("Threshold...", "Threshold"), ("Levels...", "Levels"),
            ("Soften", "Soften"), ("Color Balance...", "Color Balance"),
            ("Duotone...", "Duotone"), ("Replace Color...", "Replace Color"),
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
            ("Halftone", "Halftone"), ("Bokeh...", "Bokeh"),
            ("Strengthen", "Strengthen"),
            ("Pencil Sketch", "Pencil Sketch"), ("Old Photo", "Old Photo"),
            ("Tilt Shift", "Tilt Shift"), ("Neon Glow", "Neon Glow"),
            ("Dream Glow", "Dream Glow"),
            ("Oil Paint", "Oil Paint"), ("Cartoon", "Cartoon"),
            ("Scanlines", "Scanlines"), ("Thermal", "Thermal"),
            ("Chrome", "Chrome"), ("Kaleidoscope", "Kaleidoscope"),
        ]:
            m.add_command(label=label, command=lambda e=effect: self.apply_effect(e))
        m = tk.Menu(menubar, tearoff=0, bg=PANEL, fg=TEXT)
        menubar.add_cascade(label="Help", menu=m)
        m.add_command(label="Keyboard Shortcuts", accelerator="F1", command=self.show_shortcuts)
        m.add_command(label="Credits", command=self.show_credits)
        m.add_command(label="About Paintira", command=self.show_about)
    def build_main_toolbar(self):
        bar = tk.Frame(self.root, bg=BAR, height=48)
        bar.pack(side="top", fill="x")
        bar.pack_propagate(False)
        self._bar_icons = []
        actions = [
            ("new", self.new_image_dialog, "New Image..."),
            ("open", self.open_image, "Open Image"),
            ("save", self.quick_save, "Save"),
            ("|", None, ""),
            ("cut", self.cut_selection, "Cut"),
            ("copy", self.copy_selection, "Copy"),
            ("paste", self.paste_selection, "Paste"),
            ("|", None, ""),
            ("undo", self.undo, "Undo"), ("redo", self.redo, "Redo"),
            ("|", None, ""),
            ("sel_all", self.select_all, "Select All"),
            ("deselect", self.clear_selection, "Deselect"),
        ]
        for kind, command, tip in actions:
            if kind == "|":
                tk.Frame(bar, bg=BORDER, width=1).pack(side="left", fill="y", pady=7, padx=8)
                continue
            photo = ImageTk.PhotoImage(draw_icon(kind))
            self._bar_icons.append(photo)
            b = tk.Button(bar, image=photo, command=command,
                          bg=BAR, activebackground=ACCENT, relief="flat",
                          borderwidth=0, cursor="hand2",
                          highlightthickness=0, bd=0)
            b.pack(side="left", padx=3, pady=8)
            self.create_tooltip(b, tip)
        tk.Frame(bar, bg=BORDER, width=1).pack(side="left", fill="y", pady=7, padx=8)
        self.flat_button(bar, "−", lambda: self.set_zoom(self.zoom / 1.2),
                         width=3, tip="Zoom out").pack(side="left", padx=1)
        self.zoom_label = tk.Label(bar, text="100%", bg=BAR, fg="#ffffff",
                                   font=("Segoe UI", 9, "bold"), width=6)
        self.zoom_label.pack(side="left", padx=3)
        self.flat_button(bar, "+", lambda: self.set_zoom(self.zoom * 1.2),
                         width=3, tip="Zoom in").pack(side="left", padx=1)
        self.flat_button(bar, "Fit", self.fit_workspace, tip="Fit to window").pack(side="left", padx=4)
        tk.Frame(bar, bg=BORDER, width=1).pack(side="left", fill="y", pady=7, padx=6)
        for kind, tip, cmd in (
                ("rot_ccw", "Rotate canvas 90° CCW",
                 lambda: self.transform_canvas("Rotate 90 CCW")),
                ("rot_cw", "Rotate canvas 90° CW",
                 lambda: self.transform_canvas("Rotate 90 CW")),
                ("flip_h", "Flip active layer horizontally",
                 lambda: self.flip_active_layer("H"))):
            photo = ImageTk.PhotoImage(draw_icon(kind))
            self._bar_icons.append(photo)
            b = tk.Button(bar, image=photo, command=cmd,
                          bg=BAR, activebackground=ACCENT, relief="flat",
                          borderwidth=0, cursor="hand2",
                          highlightthickness=0, bd=0)
            b.pack(side="left", padx=3, pady=8)
            self.create_tooltip(b, tip)
        tk.Label(bar, text=f"◆ Paintira {APP_VERSION}", bg=BAR, fg=ACCENT,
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
        # live accent-colored icon of the active tool (rebuilt on every
        # select_tool, so it always matches)
        self._opt_icon_img = ImageTk.PhotoImage(draw_icon(tool, color=ACCENT))
        tk.Label(frame, image=self._opt_icon_img, bg=BAR).pack(
            side="left", padx=(12, 4))
        tk.Label(frame, text="TOOLS:", bg=BAR, fg=TEXT_DIM,
                 font=("Segoe UI", 9, "bold")).pack(side="left", padx=(0, 4))
        self._menu_chevron = ImageTk.PhotoImage(draw_icon("chevron_down"))
        b = tk.Button(frame, image=self._menu_chevron, command=self.show_tool_menu,
                      bg=BAR, activebackground=ACCENT, relief="flat",
                      borderwidth=0, cursor="hand2", highlightthickness=0, bd=0)
        b.pack(side="left", padx=(0, 8))
        self.create_tooltip(b, "Tools menu")
        tk.Label(frame, text=tool.upper(), bg=BAR, fg="#ffffff",
                 font=("Segoe UI", 9, "bold")).pack(side="left", padx=(0, 15))
        tk.Frame(frame, bg=BORDER, width=1).pack(side="left", fill="y", pady=7, padx=6)
        brush_like = tool in ("Brush", "Pencil", "Eraser", "Clone Stamp", "Spray")
        shape_like = tool in SHAPE_TOOLS
        strength_tools = STRENGTH_TOOLS
        if brush_like or shape_like or tool in strength_tools:
            tk.Label(frame, text="Size:", bg=BAR, fg=TEXT).pack(side="left", padx=(6, 3))
            size_spin = ttk.Spinbox(frame, from_=1, to=400, textvariable=self.size_var, width=5)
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
            if tool == "Saturation":
                tk.Label(frame, text="Right-drag = desaturate", bg=BAR,
                         fg=TEXT_DIM).pack(side="left", padx=10)
            if tool == "Liquify":
                tk.Label(frame, text="Drag to bend pixels with the stroke",
                         bg=BAR, fg=TEXT_DIM).pack(side="left", padx=10)
            if tool == "Pinch":
                tk.Label(frame, text="Left-drag = pinch | Right-drag = bulge",
                         bg=BAR, fg=TEXT_DIM).pack(side="left", padx=10)
        elif tool == "Gradient":
            tk.Label(frame, text="Type:", bg=BAR, fg=TEXT).pack(side="left", padx=(6, 3))
            ttk.Combobox(frame, values=["Linear", "Radial", "Conical", "Diamond"],
                         state="readonly", textvariable=self.gradient_type_var,
                         width=8).pack(side="left")
            tk.Label(frame, text="Drag = direction", bg=BAR,
                     fg=TEXT_DIM).pack(side="left", padx=12)
        elif tool in ("Fill Bucket", "Magic Wand"):
            tk.Label(frame, text="Tolerance:", bg=BAR, fg=TEXT).pack(side="left", padx=(6, 3))
            ttk.Spinbox(frame, from_=0, to=255, textvariable=self.tolerance_var,
                        width=6).pack(side="left")
            hint = ("Click an area to fill | Right = secondary color"
                    if tool == "Fill Bucket" else "Click to select a colored region")
            tk.Label(frame, text=hint, bg=BAR, fg=TEXT_DIM).pack(side="left", padx=12)
        elif tool == "Text":
            fonts = list_available_fonts()
            tk.Label(frame, text="Font:", bg=BAR, fg=TEXT).pack(side="left", padx=(6, 2))
            font_cb = ttk.Combobox(frame, values=fonts, textvariable=self.text_family_var,
                                    width=16)
            font_cb.pack(side="left")
            font_cb.bind("<<ComboboxSelected>>", lambda e: self.apply_text_style())
            tk.Label(frame, text="Size:", bg=BAR, fg=TEXT).pack(side="left", padx=(8, 2))
            txt_spin = ttk.Spinbox(frame, from_=6, to=200, textvariable=self.font_size_var,
                                    width=4)
            txt_spin.pack(side="left")
            txt_spin.bind("<Return>", lambda e: self.apply_text_style())
            self.text_style_buttons.clear()
            for key in ("B", "I", "U", "S"):
                b = tk.Button(frame, text=key, width=2,
                              bg=PANEL, fg=TEXT, relief="flat", borderwidth=0,
                              font=("Segoe UI", 9, "bold"), cursor="hand2",
                              command=lambda k=key: self.toggle_text_style(k))
                b.pack(side="left", padx=2)
                self.text_style_buttons[key] = b
            tk.Checkbutton(frame, text="Transparent", variable=self.text_transparent_var,
                           command=self.apply_text_style,
                           bg=BAR, fg=TEXT, activebackground=BAR, activeforeground=TEXT,
                           selectcolor=HEADER, highlightthickness=0, bd=0,
                           font=("Segoe UI", 9)).pack(side="left", padx=(6, 2))
            def pick_text_bg():
                picked = colorchooser.askcolor(color=self.text_bg_var.get(),
                                               title="Text background")
                if picked and picked[1]:
                    self.text_bg_var.set(picked[1].upper())
                    self.apply_text_style()
            ttk.Button(frame, text="BG…", width=5, command=pick_text_bg).pack(side="left", padx=2)
            tk.Label(frame, text="Drag = area | click outside = apply | Esc = cancel",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=10)
        elif tool == "Move":
            tk.Label(frame, text="Drag = move | Arrows = nudge (Shift=10)",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)
        elif tool == "Eyedropper":
            tk.Label(frame, text="Left = primary | Right = secondary",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)
        elif tool == "Pan":
            tk.Label(frame, text="Drag to pan the view",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)
        elif tool == "Zoom":
            tk.Label(frame, text="Left-click = zoom in | Right-click = zoom out",
                     bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)
        elif tool in MULTICLICK_TOOLS:
            if tool == "Polygon":
                hint = "Left = point | Right or first point = finish | Esc = cancel"
            else:
                hint = "3 clicks: start -> control point -> end | Esc = cancel"
            tk.Label(frame, text=hint, bg=BAR, fg=TEXT_DIM).pack(side="left", padx=6)
        else:
            tk.Label(frame, text="Drag to select",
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
        self.left_container = left_container
        self.tool_strip = tk.Frame(left_container, bg=HEADER, width=88)
        self.tool_strip.pack(side="left", fill="y")
        self.tool_strip.pack_propagate(False)
        self.tool_canvas = tk.Canvas(self.tool_strip, width=84, bg=HEADER,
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
        # pack the status bar BEFORE the expanding canvas frame — packed
        # after, the expanding frame claimed all space and the status bar
        # was squeezed to zero height (invisible in 1.x)
        self.status = tk.Frame(center, bg=BAR, height=34)
        self.status.pack(side="bottom", fill="x")
        self.status.pack_propagate(False)
        canvas_frame = tk.Frame(center, bg=BORDER)
        canvas_frame.pack(fill="both", expand=True, padx=5, pady=5)
        self.left_ruler = tk.Canvas(canvas_frame, width=26, bg=HEADER,
                                    highlightthickness=0)
        self.left_ruler.grid(row=1, column=0, sticky="ns")
        self.top_ruler = tk.Canvas(canvas_frame, height=24, bg=HEADER,
                                   highlightthickness=0)
        self.top_ruler.grid(row=0, column=1, sticky="ew")
        self._corner_ruler = tk.Frame(canvas_frame, bg=HEADER)
        self._corner_ruler.grid(row=0, column=0, sticky="nsew")
        self.left_ruler.grid_remove()
        self.top_ruler.grid_remove()
        self._corner_ruler.grid_remove()
        self.canvas = tk.Canvas(canvas_frame, bg="#1a1a20", highlightthickness=1,
                                highlightbackground=BORDER, highlightcolor=ACCENT,
                                cursor="none")
        self.canvas.grid(row=1, column=1, sticky="nsew")
        self.v_scroll = ttk.Scrollbar(canvas_frame, orient="vertical",
                                      command=self.canvas.yview)
        self.v_scroll.grid(row=1, column=2, sticky="ns")
        self.h_scroll = ttk.Scrollbar(canvas_frame, orient="horizontal",
                                      command=self.canvas.xview)
        self.h_scroll.grid(row=2, column=1, sticky="ew")
        self.canvas.configure(
            xscrollcommand=lambda *a: (self.h_scroll.set(*a), self.on_canvas_scroll()),
            yscrollcommand=lambda *a: (self.v_scroll.set(*a), self.on_canvas_scroll()))
        canvas_frame.rowconfigure(1, weight=1)
        canvas_frame.columnconfigure(1, weight=1)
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
        # self.status was already created and packed above (bottom of the
        # center frame) — only fill it with content here.
        # segmented status bar: each info block sits on its own slightly
        # darker inset pill, like a modern editor
        seg_bg = "#1b1d26"
        self.position_label = tk.Label(self.status, text="X:    0  Y:    0",
                                       bg=seg_bg, fg=TEXT, anchor="e",
                                       font=("Consolas", 9), padx=10)
        self.position_label.pack(side="right", padx=(0, 6), pady=4, fill="y")
        zoom_seg = tk.Frame(self.status, bg=seg_bg)
        zoom_seg.pack(side="right", padx=(0, 6), pady=4, fill="y")
        tk.Label(zoom_seg, text="Zoom:", bg=seg_bg, fg=TEXT_DIM,
                 font=("Segoe UI", 9)).pack(side="left", padx=(10, 2), pady=2)
        self.zoom_status_label = tk.Label(zoom_seg, text="100%", bg=seg_bg,
                                          fg=TEXT, font=("Consolas", 9), width=5)
        self.zoom_status_label.pack(side="left", padx=(0, 2))
        self.zoom_slider = ttk.Scale(zoom_seg, from_=10, to=500, orient="horizontal",
                                     command=self.zoom_from_slider, length=110)
        self._zoom_busy = True
        self.zoom_slider.set(100)
        self._zoom_busy = False
        self.zoom_slider.pack(side="left", padx=(0, 10))
        self.status_label = tk.Label(self.status, text="", bg=seg_bg, fg=TEXT_DIM,
                                     anchor="w", font=("Segoe UI", 9), padx=12)
        self.status_label.pack(side="left", padx=6, pady=4, fill="y")
        right_container = tk.Frame(body, bg=PANEL, width=310)
        right_container.pack(side="right", fill="y")
        self.right_container = right_container
        right_container.pack_propagate(False)
        self.right_scroll = ScrollableFrame(right_container, bg=PANEL)
        self.right_scroll.pack(fill="both", expand=True)
        self.build_right_panels(self.right_scroll.inner)
        self.left_scroll.bind_children()
        self.right_scroll.bind_children()
        self._bind_tool_wheel(self.tool_inner)
    def toggle_rulers(self):
        if self.show_rulers_var.get():
            self.left_ruler.grid()
            self.top_ruler.grid()
            self._corner_ruler.grid()
        else:
            self.left_ruler.grid_remove()
            self.top_ruler.grid_remove()
            self._corner_ruler.grid_remove()
        self.draw_rulers()
    def on_canvas_scroll(self):
        if self.show_rulers_var.get():
            self.draw_rulers()
    def draw_rulers(self):
        if not hasattr(self, "top_ruler") or not self.show_rulers_var.get():
            return
        z = self.zoom
        self.top_ruler.delete("all")
        step = 50
        while step * z < 40:
            step *= 2
        origin = self.canvas.canvasx(0) / z
        first = int(origin // step) * step
        w = self.top_ruler.winfo_width()
        x = float(first)
        while True:
            sx = x * z - self.canvas.canvasx(0)
            if sx > w + 10:
                break
            if sx > -10:
                self.top_ruler.create_line(sx, 14, sx, 20, fill="#8f8fa3")
                self.top_ruler.create_text(sx + 3, 2, text=str(int(x)),
                                           anchor="nw", fill="#c6c6d0",
                                           font=("Consolas", 7))
            for k in range(1, 5):
                mx = (x + step * k / 5) * z - self.canvas.canvasx(0)
                if mx > -10 and mx < w + 10:
                    self.top_ruler.create_line(mx, 17, mx, 20, fill="#6d6d7d")
            x += step
        self.left_ruler.delete("all")
        origin = self.canvas.canvasy(0) / z
        first = int(origin // step) * step
        h = self.left_ruler.winfo_height()
        y = float(first)
        while True:
            sy = y * z - self.canvas.canvasy(0)
            if sy > h + 10:
                break
            if sy > -10:
                self.left_ruler.create_line(14, sy, 20, sy, fill="#8f8fa3")
                self.left_ruler.create_text(2, sy + 2, text=str(int(y)),
                                            anchor="nw", fill="#c6c6d0",
                                            font=("Consolas", 7))
            for k in range(1, 5):
                my = (y + step * k / 5) * z - self.canvas.canvasy(0)
                if my > -10 and my < h + 10:
                    self.left_ruler.create_line(17, my, 20, my, fill="#6d6d7d")
            y += step
    def toggle_fullscreen(self):
        fs = self.root.attributes("-fullscreen")
        self.root.attributes("-fullscreen", not fs)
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
            ("Selection", ["Rectangle Select", "Ellipse Select",
                           "Lasso", "Magic Wand"]),
            ("Draw", ["Pencil", "Brush", "Eraser", "Clone Stamp",
                      "Smudge", "Dodge", "Burn", "Blur", "Sharpen",
                      "Saturation", "Liquify", "Pinch", "Spray", "Gradient"]),
            ("Shape/Text", ["Line", "Rectangle", "Ellipse", "Rounded Rectangle",
                            "Triangle", "Diamond", "Hexagon", "Pentagon",
                            "Cross", "Moon", "Speech Bubble", "Star",
                            "Arrow", "Heart", "Polygon", "Curve",
                            "Text", "Fill Bucket"]),
            ("Modify", ["Move", "Crop", "Eyedropper", "Pan", "Zoom"]),
        ]
        self.tool_buttons = {}
        self._tool_icons = {}
        inner = self.tool_inner
        inner.columnconfigure(0, weight=1)
        inner.columnconfigure(1, weight=1)
        # two columns keep the whole toolbox visible without a mile of
        # scrolling (1.x packed everything into one long single column)
        row = 0
        tk.Label(inner, text="PAINTIRA", bg=HEADER, fg=ACCENT,
                 font=("Segoe UI", 6, "bold")).grid(row=row, column=0,
                                                    columnspan=2, sticky="ew",
                                                    pady=(6, 0))
        row += 1
        tk.Frame(inner, bg=ACCENT, height=1).grid(row=row, column=0,
                                                  columnspan=2, sticky="ew",
                                                  padx=10, pady=(2, 4))
        row += 1
        for gindex, (gname, tools) in enumerate(groups):
            tk.Label(inner, text=gname, bg=HEADER, fg=TEXT_DIM,
                     font=("Segoe UI", 7, "bold")).grid(row=row, column=0,
                                                        columnspan=2, sticky="ew")
            row += 1
            for i, name in enumerate(tools):
                normal = ImageTk.PhotoImage(draw_icon(name, color=ICON_EDGE))
                active = ImageTk.PhotoImage(draw_icon(name, color="#ffffff"))
                self._tool_icons[name] = (normal, active)
                b = tk.Button(inner, image=normal, width=34,
                              bg=PANEL, activebackground=ACCENT,
                              activeforeground="#ffffff", relief="flat", borderwidth=0,
                              cursor="hand2", highlightthickness=0, bd=0,
                              command=lambda n=name: self.select_tool(n))
                b.grid(row=row + i // 2, column=i % 2, padx=2, pady=1, sticky="ew")
                b.bind("<Enter>", lambda e, bt=b: bt.configure(bg=HOVER) if bt["bg"] == PANEL else None)
                b.bind("<Leave>", lambda e, bt=b: bt.configure(bg=PANEL) if bt["bg"] == HOVER else None)
                self.tool_buttons[name] = b
                hotkey = self._hotkey_for(name)
                self.create_tooltip(b, f"{name} ({hotkey})" if hotkey else name)
            row += (len(tools) + 1) // 2
            if gindex < len(groups) - 1:
                tk.Frame(inner, bg=BORDER, height=1).grid(row=row, column=0,
                                                          columnspan=2,
                                                          sticky="ew",
                                                          padx=4, pady=3)
                row += 1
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
        body = self.make_section(parent, "TRANSFORM")
        tgrid = tk.Frame(body, bg=PANEL)
        tgrid.pack(fill="x", padx=10, pady=6)
        t_actions = [
            ("Flip H", lambda: self.flip_active_layer("H")),
            ("Flip V", lambda: self.flip_active_layer("V")),
            ("Rot CW", lambda: self.transform_canvas("Rotate 90 CW")),
            ("Rot CCW", lambda: self.transform_canvas("Rotate 90 CCW")),
            ("Scale...", self.scale_image),
            ("Offset...", self.offset_image),
            ("Rotate...", self.rotate_arbitrary),
            ("Flatten", self.flatten_all),
        ]
        for i, (label, cmd) in enumerate(t_actions):
            self.flat_button(tgrid, label, cmd, width=11).grid(
                row=i // 2, column=i % 2, padx=2, pady=2, sticky="ew")
        tgrid.columnconfigure(0, weight=1)
        tgrid.columnconfigure(1, weight=1)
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
        wheel_wrap = tk.Frame(body, bg=PANEL)
        wheel_wrap.pack(fill="x", padx=10)
        self.wheel_canvas = tk.Canvas(wheel_wrap, width=WHEEL_SIZE, height=WHEEL_SIZE,
                                      bg=PANEL, highlightthickness=0,
                                      highlightbackground=BORDER)
        self.wheel_canvas.pack(pady=(4, 8))
        self.draw_color_wheel()
        self.wheel_canvas.bind("<Button-1>", self.pick_wheel_color)
        self.wheel_canvas.bind("<B1-Motion>", self.pick_wheel_color)
        rgb_frame = tk.Frame(body, bg=PANEL)
        rgb_frame.pack(fill="x", padx=10, pady=6)
        for row, (label, var) in enumerate([("R", self.r_var),
                                            ("G", self.g_var),
                                            ("B", self.b_var)]):
            tk.Label(rgb_frame, text=label, bg=PANEL, fg=TEXT, width=2).grid(
                row=row, column=0, sticky="w")
            spin = ttk.Spinbox(rgb_frame, from_=0, to=255, textvariable=var, width=4,
                               command=self.rgb_changed)
            spin.grid(row=row, column=1, padx=2, pady=1, sticky="w")
            spin.bind("<Return>", lambda e: self.rgb_changed())
        tk.Label(rgb_frame, text="Hex", bg=PANEL, fg=TEXT).grid(
            row=0, column=2, sticky="w", padx=(10, 2))
        hex_entry = ttk.Entry(rgb_frame, textvariable=self.hex_var, width=8)
        hex_entry.grid(row=0, column=3, sticky="w")
        hex_entry.bind("<Return>", self.apply_hex_color)
        tk.Label(rgb_frame, text="A", bg=PANEL, fg=TEXT, width=2).grid(
            row=1, column=2, sticky="w", padx=(10, 2))
        ttk.Scale(rgb_frame, from_=0, to=255, orient="horizontal",
                  variable=self.alpha_var, length=58).grid(
            row=1, column=3, sticky="w")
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
        ttk.Combobox(row, values=["None", "Mirror X", "Mirror Y", "Both",
                                  "Radial 4", "Radial 8"],
                     state="readonly", textvariable=self.symmetry_var,
                     width=12).pack(side="left", padx=3)
        srow = self.add_scale_row(body, "Smoothing", self.smooth_var, 0, 100, length=100)
        tk.Label(srow, text="%", bg=PANEL, fg=TEXT_DIM).pack(side="left")
        jrow = self.add_scale_row(body, "Size jitter", self.jitter_size_var, 0, 100, length=100)
        tk.Label(jrow, text="%", bg=PANEL, fg=TEXT_DIM).pack(side="left")
        jrow2 = self.add_scale_row(body, "Opacity jitter", self.jitter_opacity_var, 0, 100, length=100)
        tk.Label(jrow2, text="%", bg=PANEL, fg=TEXT_DIM).pack(side="left")
        self.brush_preview = tk.Canvas(body, width=64, height=64, bg=PANEL,
                                       highlightthickness=0)
        self.brush_preview.pack(pady=4)
        self.update_brush_preview()
        self.flat_button(body, "Reset Brush Defaults", self.reset_brush_defaults).pack(
            fill="x", padx=10, pady=4)
        # one-click brush presets (also available while the panel is
        # scrolled away — the app stores the current values)
        presets = [
            ("Thin Pencil", dict(size=2, hardness=100, opacity=100, spacing=1)),
            ("Standard", dict(size=8, hardness=80, opacity=100, spacing=15)),
            ("Soft Round", dict(size=24, hardness=30, opacity=80, spacing=8)),
            ("Marker", dict(size=32, hardness=100, opacity=90, spacing=20)),
            ("Airbrush", dict(size=40, hardness=10, opacity=45, spacing=4)),
        ]
        grid = tk.Frame(body, bg=PANEL)
        grid.pack(fill="x", padx=10, pady=(4, 6))
        for i, (name, values) in enumerate(presets):
            self.flat_button(grid, name,
                             lambda v=values: self.apply_brush_preset(v),
                             width=11).grid(row=i // 3, column=i % 3,
                                            padx=1, pady=1, sticky="ew")
        for c in range(3):
            grid.columnconfigure(c, weight=1)
    def apply_brush_preset(self, values):
        """Load a brush preset into the live tool settings."""
        self.size_var.set(values["size"])
        self.hardness_var.set(values["hardness"])
        self.opacity_var.set(values["opacity"])
        self.spacing_var.set(values["spacing"])
        self.brush_shape_var.set("Round")
        self.jitter_size_var.set(0)
        self.jitter_opacity_var.set(0)
        self.smooth_var.set(30)
        self.update_brush_from_var()
        self.update_brush_preview()
        self.status_label.configure(text=f"Brush preset loaded: "
                                     f"{values['size']}px / {values['hardness']}% hard")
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
        buttons2 = tk.Frame(body, bg=PANEL)
        buttons2.pack(fill="x", padx=10, pady=(0, 6))
        for text, cmd in [
            ("Border…", lambda: self.modify_selection("Border")),
            ("Opaque", lambda: self.modify_selection("Opaque")),
            ("Stroke", self.stroke_selection),
            ("90°CW", lambda: self.transform_selection_content("Rotate 90 CW")),
            ("90°CCW", lambda: self.transform_selection_content("Rotate 90 CCW")),
            ("FlipH", lambda: self.transform_selection_content("Flip Horizontal")),
            ("FlipV", lambda: self.transform_selection_content("Flip Vertical")),
        ]:
            self.flat_button(buttons2, text, cmd, width=5).pack(side="left", padx=1)
    def build_workflow_section(self, parent):
        body = self.make_section(parent, "WORKFLOW")
        row = tk.Frame(body, bg=PANEL)
        row.pack(fill="x", padx=10, pady=3)
        tk.Label(row, text="Type:", bg=PANEL, fg=TEXT, width=12, anchor="w").pack(side="left")
        ttk.Combobox(row, values=["Blur", "Brush", "Gradient", "Sharpen",
                                  "Grayscale", "Invert", "Sepia"], state="readonly",
                     textvariable=self.workflow_type_var, width=12).pack(side="left", padx=3)
        ttk.Button(body, text="Run", command=self.run_workflow).pack(fill="x", padx=10, pady=3)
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
        self.make_check(body, "Autosave (every 2 min)", self.autosave_var,
                        self.apply_performance_settings).pack(fill="x", padx=10, pady=1)
        self.flat_button(body, "Rebuild Display", self.apply_performance_settings).pack(
            fill="x", padx=10, pady=3)
        self.flat_button(body, "Clear Undo History", self.clear_history).pack(
            fill="x", padx=10, pady=3)
    def clear_history(self):
        if not messagebox.askyesno("Clear Undo History", "Delete the entire undo history?"):
            return
        self.undo_stack.clear()
        self.redo_stack.clear()
        self.history_labels = ["New Image"]
        self.redo_labels.clear()
        self.refresh_history()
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
                 ("BoxBlur", "Box Blur"), ("Pixelize", "Pixelize"),
                 ("PencilSketch", "Pencil Sketch"), ("OldPhoto", "Old Photo"),
                 ("TiltShift", "Tilt Shift"), ("NeonGlow", "Neon Glow"),
                 ("DreamGlow", "Dream Glow"), ("Vibrance", "Vibrance"),
                 ("GradMap", "Gradient Map"), ("ChanMix…", "Channel Mixer")]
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
        # compact ASCII buttons: emoji/arrows rendered as tofu boxes with
        # several system fonts, and the old row overflowed the panel
        for text, command, tip in [
            ("+", self.add_layer, "New layer"),
            ("Dup", self.duplicate_layer, "Duplicate layer"),
            ("-", self.delete_layer, "Delete layer"),
            ("Up", self.move_layer_up, "Move up"),
            ("Dn", self.move_layer_down, "Move down"),
            ("Lck", self.toggle_layer_lock, "Lock / unlock layer"),
            ("A", lambda: self.toggle_alpha_lock(self.active_layer), "Alpha lock (preserve transparency)"),
            ("Ren", self.rename_layer, "Rename"),
        ]:
            b = tk.Button(lb, text=text, command=command,
                          bg=PANEL, fg=TEXT, activebackground=ACCENT,
                          activeforeground="#ffffff", relief="flat",
                          borderwidth=0, cursor="hand2", highlightthickness=0,
                          font=("Segoe UI", 8, "bold"), width=3, pady=2)
            b.pack(side="left", padx=1)
            self.create_tooltip(b, tip)
        self._vis_icons = {
            key: ImageTk.PhotoImage(draw_icon(kind, color=ICON_EDGE))
            for key, kind in (("on", "eye"), ("off", "eye_off"))}
        vis_btn = tk.Button(lb, image=self._vis_icons["on"],
                            command=lambda: self.toggle_layer_visibility(),
                            bg=PANEL, activebackground=ACCENT, relief="flat",
                            borderwidth=0, cursor="hand2", highlightthickness=0)
        vis_btn.pack(side="left", padx=1)
        self.create_tooltip(vis_btn, "Toggle visibility")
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
        self.history_list.bind("<ButtonRelease-1>", self.history_seek)
        hb = tk.Frame(history_tab, bg=PANEL)
        hb.pack(fill="x", padx=6, pady=(0, 8))
        self.flat_button(hb, "↶ Undo", self.undo).pack(side="left", padx=2)
        self.flat_button(hb, "Redo ↷", self.redo).pack(side="left", padx=2)
        tk.Label(hb, text="click an entry to undo back to it",
                 bg=PANEL, fg=TEXT_DIM, font=("Segoe UI", 8)).pack(side="left", padx=6)
        info_tab = tk.Frame(notebook, bg=PANEL)
        notebook.add(info_tab, text="  Info  ")
        self.info_label = tk.Label(info_tab, textvariable=self.info_text_var,
                                   bg=PANEL, fg=TEXT, justify="left", anchor="nw",
                                   font=("Consolas", 9), wraplength=260)
        self.info_label.pack(fill="both", expand=True, padx=10, pady=10)
        pal_tab = tk.Frame(notebook, bg=PANEL)
        notebook.add(pal_tab, text="  Palettes  ")
        self.build_palettes_tab(pal_tab)
        if hasattr(self, "right_scroll"):
            self.right_scroll.bind_widget(notebook)
    def build_palettes_tab(self, parent):
        intro = tk.Label(parent, text="Click a swatch to set the primary color",
                         bg=PANEL, fg=TEXT_DIM, font=("Segoe UI", 8))
        intro.pack(fill="x", padx=8, pady=(6, 2))
        for name, colors in PALETTES.items():
            hdr = tk.Label(parent, text=name.upper(), bg=HEADER, fg="#ffffff",
                           font=("Segoe UI", 8, "bold"), anchor="w")
            hdr.pack(fill="x", padx=4, pady=(6, 1))
            row = tk.Frame(parent, bg=PANEL)
            row.pack(fill="x", padx=8)
            for col in colors:
                sw = tk.Label(row, bg=col, width=2, height=1, relief="flat",
                              highlightbackground=BORDER, highlightthickness=1,
                              cursor="hand2")
                sw.pack(side="left", padx=1, pady=1)
                sw.bind("<Button-1>", lambda e, c=col: self.set_color(c, "primary"))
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
        if self.text_editing:
            self.apply_text_style()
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
            r = max(0, min(255, int(self.r_var.get())))
            g = max(0, min(255, int(self.g_var.get())))
            b = max(0, min(255, int(self.b_var.get())))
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
            self.brush_size = max(1, min(400, int(self.size_var.get())))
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
        self.jitter_size_var.set(0)
        self.jitter_opacity_var.set(0)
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
    def fill_bucket(self, x, y, button):
        """Flood fill with tolerance. Honors the active selection and the
        layer's alpha lock; only the flooded region is repainted instead
        of rebuilding the whole display."""
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
            return "break"
        color = self.get_draw_color(button=button)
        # compute the fill on scratch copies first (the live buffer must
        # not be detached before save_history: cow_all() would swap the
        # live buffer and the fill would land in an orphaned copy)
        before = self.active_image().copy()
        working = before.copy()
        try:
            ImageDraw.floodfill(working, (x, y), color,
                                thresh=max(0, int(self.tolerance_var.get())))
        except Exception:
            self.status_label.configure(text="Fill Bucket: click inside the canvas.")
            return "break"
        diff = ImageChops.difference(before, working)
        changed = ImageChops.lighter(ImageChops.lighter(ImageChops.lighter(
            diff.getchannel("R"), diff.getchannel("G")), diff.getchannel("B")),
            diff.getchannel("A"))
        mask = changed.point(lambda p: 255 if p else 0)
        if self.layers[self.active_layer].get("alpha_lock", False):
            opaque = before.getchannel("A").point(lambda p: 255 if p > 0 else 0)
            mask = ImageChops.multiply(mask, opaque)
        if self.selection_mask is not None:
            mask = ImageChops.multiply(mask, self.selection_mask)
        box = mask.getbbox()
        if box is None:
            self.status_label.configure(text="Fill Bucket: nothing changed.")
            return "break" if button == 3 else None
        self.save_history("Fill Bucket")
        layer_img = self.detach_active()
        layer_img.paste(working, (0, 0), mask)
        self.update_display_region(box)
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()
        return "break" if button == 3 else None
    def resample_for_zoom(self):
        if getattr(self, "_zoom_preview", False):
            # wheel is spinning: NEAREST preview now, HQ resample follows
            # once the wheel settles (see set_zoom_fast)
            return RESAMPLE_NEAR
        if self.zoom >= 1.0:
            return RESAMPLE_BILINEAR if self.smooth_upscale_var.get() else RESAMPLE_NEAR
        return RESAMPLE_BOX if self.fast_render_var.get() else RESAMPLE_LANCZOS
    def set_zoom_fast(self, value):
        """Live wheel zoom: cheap NEAREST preview on every tick, one
        full-quality rebuild ~160 ms after the last tick."""
        if self._zoom_hq_job is not None:
            try:
                self.root.after_cancel(self._zoom_hq_job)
            except tk.TclError:
                pass
        self._zoom_preview = True
        self.set_zoom(value)
        self._zoom_hq_job = self.root.after(160, self._zoom_hq_rebuild)
    def _zoom_hq_rebuild(self):
        self._zoom_hq_job = None
        if not self._zoom_preview:
            return
        self._zoom_preview = False
        self.rebuild_display()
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
        # Composite at native resolution first, then scale the merged
        # result once. Upscaling every layer to display size (the old
        # approach) multiplied the per-layer cost by zoom^2 and made
        # every zoom/pan stutter on large canvases.
        res = self.resample_for_zoom()
        result = self.composite_image()
        if result.size != size:
            result = result.resize(size, res)
        return result
    def _dirty_full(self):
        return (0, 0, self.workspace_width, self.workspace_height)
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
        if getattr(self, "text_editing", False):
            self.commit_text()
        self.cancel_pending_display()
        self.clamp_current_zoom()
        scaled_size = (max(1, int(self.workspace_width * self.zoom)),
                       max(1, int(self.workspace_height * self.zoom)))
        merged = self.composite_scaled(scaled_size)
        checker = self.make_checker(scaled_size)
        checker.paste(merged.convert("RGB"), mask=merged.getchannel("A"))
        self.display_rgb = checker
        self.display_size = scaled_size
        self._tiled_display = self.get_photo_paste_mode() == "rebuild"
        if self._tiled_display:
            # PhotoImage.paste cannot patch regions here: render as tiles
            self.tk_image = None
            self._build_tile_display()
        else:
            # Building one giant PhotoImage in a single Tk call freezes
            # the UI for very large canvases; feed it in slices so the
            # event loop can breathe between them.
            slice_px = 512
            self.tk_image = ImageTk.PhotoImage(checker)
            if checker.size[1] > slice_px:
                self._feed_photo_incrementally(checker, slice_px)
            self._photo_paste_obj = None
            self._photo_paste_mode = None
            self._photo_paste_kw = None
        if self._tiled_display:
            self.canvas.configure(scrollregion=(0, 0, scaled_size[0], scaled_size[1]))
        elif self.image_item is None:
            self.image_item = self.canvas.create_image(0, 0, anchor="nw", image=self.tk_image)
        else:
            self.canvas.itemconfigure(self.image_item, image=self.tk_image)
        self.canvas.configure(scrollregion=(0, 0, scaled_size[0], scaled_size[1]))
        self.draw_grid_overlay()
        self.redraw_selection_overlay()
        self.raise_overlays()
        self.draw_rulers()
    def _feed_photo_incrementally(self, image, slice_px):
        """Push the photo to Tk in horizontal slices with idle breaks.
        PhotoImage.paste copies synchronously; one 16 MP call was enough
        to freeze the UI for hundreds of milliseconds. Slicing with
        after_idle keeps the loop responsive while it uploads.
        """
        mode = self.get_photo_paste_mode()
        if mode == "rebuild":
            return
        width, height = image.size
        state = {"y": 0}
        def step():
            y = state["y"]
            if y >= height:
                return
            y2 = min(height, y + slice_px)
            band = image.crop((0, y, width, y2))
            box = (0, y, width, y2)
            try:
                if mode == "keyword":
                    try:
                        self.tk_image.paste(band, **{self._photo_paste_kw: box})
                    except TypeError:
                        self.tk_image.paste(band, **{self._photo_paste_kw: (0, y)})
                elif mode == "pos":
                    self.tk_image.paste(band, box)
            except Exception:
                return
            state["y"] = y2
            self.root.after_idle(step)
        self.root.after_idle(step)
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
    # ---- tiled display fallback --------------------------------------
    # Environments whose PhotoImage.paste() only accepts a full image
    # (Pillow >= 9.1 without coords) would rebuild the whole canvas on
    # every brush dab. Rendering the display as a grid of tile photos
    # lets us swap only the tiles that intersect the dirty box.
    def _tile_layout(self):
        w, h = self.display_size
        cols = max(1, (w + self.display_tile_size - 1) // self.display_tile_size)
        rows = max(1, (h + self.display_tile_size - 1) // self.display_tile_size)
        return cols, rows
    def _build_tile_display(self):
        """Replace the single image item with per-tile image items."""
        cols, rows = self._tile_layout()
        self.canvas.delete("display_tile")
        if self.image_item is not None:
            self.canvas.delete(self.image_item)
            self.image_item = None
        # drop the old photo references only AFTER the canvas items that
        # used them are gone, otherwise GC destroys Tk images still in use
        self._tile_photos = {}
        self._tile_ids = [[None] * rows for _ in range(cols)]
        for tx in range(cols):
            for ty in range(rows):
                x0 = tx * self.display_tile_size
                y0 = ty * self.display_tile_size
                x1 = min(self.display_size[0], x0 + self.display_tile_size)
                y1 = min(self.display_size[1], y0 + self.display_tile_size)
                tile_img = self.display_rgb.crop((x0, y0, x1, y1))
                photo = ImageTk.PhotoImage(tile_img)
                item = self.canvas.create_image(
                    x0, y0, anchor="nw", image=photo, tags=("display_tile",))
                self._tile_ids[tx][ty] = item
                # one reference per live tile keeps the Tk image alive;
                # the previous photo is released only after itemconfigure
                # has already pointed the item at the new one
                self._tile_photos[item] = photo
    def _update_tiles_in_box(self, sx0, sy0, sx1, sy1):
        """Swap only tiles intersecting the dirty screen box."""
        ts = self.display_tile_size
        cols, rows = self._tile_layout()
        tx0 = max(0, sx0 // ts)
        tx1 = min(cols - 1, (sx1 - 1) // ts)
        ty0 = max(0, sy0 // ts)
        ty1 = min(rows - 1, (sy1 - 1) // ts)
        if tx1 < tx0 or ty1 < ty0:
            return False
        touched = 0
        for tx in range(tx0, tx1 + 1):
            for ty in range(ty0, ty1 + 1):
                x0, y0 = tx * ts, ty * ts
                x1 = min(self.display_size[0], x0 + ts)
                y1 = min(self.display_size[1], y0 + ts)
                if x1 <= sx0 or y1 <= sy0 or x0 >= sx1 or y0 >= sy1:
                    continue
                tile_img = self.display_rgb.crop((x0, y0, x1, y1))
                photo = ImageTk.PhotoImage(tile_img)
                item = self._tile_ids[tx][ty]
                if item is None:
                    item = self.canvas.create_image(
                        x0, y0, anchor="nw", image=photo, tags=("display_tile",))
                    self._tile_ids[tx][ty] = item
                else:
                    self.canvas.itemconfigure(item, image=photo)
                # replace the reference for this tile: the old photo is
                # released only now that the item no longer displays it
                # (a plain list + trim let GC destroy images still shown,
                # which punched blank holes into the canvas)
                self._tile_photos[item] = photo
                touched += 1
        return touched > 0
    def update_display_region(self, box, raise_overlay=True):
        try:
            if self.display_rgb is None or (self.tk_image is None
                                            and not self._tiled_display):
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
            # oversized patch: cheaper to re-render the whole display than
            # to resample a near-full-canvas crop. In tile mode the swap
            # touches only the intersecting tiles, so it stays cheap even
            # for full-canvas dirty boxes.
            total = self.workspace_width * self.workspace_height
            if not self._tiled_display and total > 0 \
                    and (x1 - x0) * (y1 - y0) > total * 0.88:
                self.rebuild_display()
                return
            target_size = (sx1 - sx0, sy1 - sy0)
            patch = Image.new("RGBA", target_size, (0, 0, 0, 0))
            resample = self.resample_for_zoom()
            source_box = (x0, y0, x1, y1)
            for layer in self.layers:
                if not layer["visible"]:
                    continue
                raw = layer["image"]
                if raw.size == target_size and source_box == (0, 0, self.workspace_width, self.workspace_height):
                    scaled_crop = raw
                else:
                    # Crop at native resolution, THEN scale the crop to the
                    # display patch size. resize(..., box=...) would resample
                    # the source region to a size that does not match the
                    # zoom factor and produced blank patches.
                    scaled_crop = raw.crop(source_box).resize(target_size, resample)
                self._compose_layer_over(patch, scaled_crop,
                                         int(layer.get("opacity", 255)),
                                         layer.get("mode", "Normal"))
            checker = self.make_checker(target_size, (sx0, sy0))
            checker.paste(patch.convert("RGB"), mask=patch.getchannel("A"))
            self.display_rgb.paste(checker, (sx0, sy0))
            if self._tiled_display:
                # tile mode: swap only the tiles that actually changed
                if not self._update_tiles_in_box(sx0, sy0, sx1, sy1):
                    return
            else:
                self.paste_tk_image(checker, (sx0, sy0, sx1, sy1))
            self._note_display_refresh()
            if raise_overlay:
                self.raise_overlays()
        except Exception:
            # fallback: full rebuild instead of silently dead painting
            self.rebuild_display()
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
        if not self._tiled_display and total > 0 and w * h > total * 0.88:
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
            self.canvas.tag_raise("multiclick_preview")
            self.canvas.tag_raise("text_frame")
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
        if self.text_editing:
            self.commit_text()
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
            # X11 delivers Button-4/5 with delta == 0 — read the wheel
            # direction from the button number, not only from delta
            num = getattr(event, "num", 0)
            up = num == 4 or (num not in (4, 5) and event.delta > 0)
            self.set_zoom_fast(self.zoom * (1.1 if up else 1 / 1.1))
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
        self.setup_autosave()
        self.refresh_history()
        self.clamp_current_zoom()
        self.sync_zoom_ui()
        self.rebuild_display()
        self.update_perf_info()
    def setup_autosave(self):
        """(Re)start or stop the crash-recovery autosave timer."""
        try:
            enabled = bool(self.autosave_var.get())
        except (ValueError, tk.TclError):
            enabled = False
        if self._autosave_timer is not None:
            try:
                self.root.after_cancel(self._autosave_timer)
            except tk.TclError:
                pass
            self._autosave_timer = None
        if enabled:
            self._autosave_timer = self.root.after(
                AUTOSAVE_INTERVAL_MS, self._autosave_tick)
    def _autosave_tick(self):
        self._autosave_timer = None
        try:
            if self.autosave_var.get() and self._dirty:
                if self.file_path:
                    base = os.path.splitext(self.file_path)[0]
                else:
                    # never scatter autosave files in the working directory
                    base = os.path.join(tempfile.gettempdir(), "paintira_untitled")
                path = f"{base}.autosave.png"
                try:
                    self.composite_image().save(path)
                    self.status_label.configure(
                        text=f"Autosaved to {os.path.basename(path)}")
                except Exception as error:
                    self.status_label.configure(
                        text=f"Autosave failed: {error}")
        except (ValueError, tk.TclError):
            pass
        if self.autosave_var.get():
            self._autosave_timer = self.root.after(
                AUTOSAVE_INTERVAL_MS, self._autosave_tick)
    def update_perf_info(self):
        if not hasattr(self, "perf_info_var"):
            return
        current_mp = (self.workspace_width * self.workspace_height
                      * self.zoom * self.zoom) / 1_000_000
        self.perf_info_var.set(
            f"Budget: {self.max_display_pixels / 1_000_000:.0f} MP | "
            f"Now: {current_mp:.1f} MP | "
            f"Zoom cap: {self.zoom_cap():.2f}x | "
            f"History: {self.max_history}\n"
            f"Refresh: {self._fps:.0f} upd/s | "
            f"Undo RAM: {self._history_mb():.1f} MB"
        )
    def _note_display_refresh(self):
        """Counts display patches pushed per second (refresh meter)."""
        now = time.monotonic()
        self._fps_ticks += 1
        elapsed = now - self._fps_window_start
        if elapsed >= 1.0:
            self._fps = self._fps_ticks / elapsed
            self._fps_ticks = 0
            self._fps_window_start = now
    def _history_mb(self):
        if self._history_rev != self._history_mb_rev:
            self._history_bytes = self._measure_history_bytes()
            self._history_mb_rev = self._history_rev
        return self._history_bytes / (1024 * 1024)
    def get_brush_mask(self, size, hardness, shape):
        key = (size, int(hardness), shape)
        cached = self.brush_cache.get(key)
        if cached is not None:
            return cached
        mask = Image.new("L", (size, size), 0)
        draw = ImageDraw.Draw(mask)
        if shape == "Square":
            draw.rectangle((0, 0, size - 1, size - 1), fill=255)
        elif shape == "Diamond":
            c = (size - 1) / 2
            draw.polygon([(c, 0), (size - 1, c), (c, size - 1), (0, c)], fill=255)
        else:
            draw.ellipse((0, 0, size - 1, size - 1), fill=255)
        if hardness < 100:
            # soft edge via blur + renormalize: the old per-pixel Python
            # loop cost size^2 interpreted steps per unique mask — with
            # size jitter that ran for every dab and stalled the stroke
            radius = size / 2.0
            sigma = max(0.5, radius * (100 - hardness) / 300.0)
            blurred = mask.filter(ImageFilter.GaussianBlur(sigma))
            _mn, peak = blurred.getextrema()
            if peak > 0:
                mask = blurred.point(lambda p: min(255, p * 255 // peak))
            else:
                mask = blurred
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
        if mode == "Add":
            return ImageChops.add(base, top)
        if mode == "Subtract":
            return ImageChops.subtract(base, top)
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
        if self.current_tool == "Pencil":
            # A pencil draws one continuous hard line per segment (see
            # apply_pencil_stamp), not a chain of overlapping round
            # dabs — spacing is irrelevant, so make each segment one stamp.
            eff_spacing = 10 ** 9
        return {
            "size": size, "hardness": hardness, "alpha": alpha,
            "color": (r, g, b, alpha), "mode": self.blend_var.get(),
            "shape": self.brush_shape_var.get(), "symmetry": self.symmetry_var.get(),
            "spacing": eff_spacing,
            "eraser": self.current_tool == "Eraser",
            "clone": self.current_tool == "Clone Stamp",
            "tool": self.current_tool, "strength": strength,
            "button": button,
            "jitter_size": int(self.jitter_size_var.get()),
            "jitter_opacity": int(self.jitter_opacity_var.get()),
            "alpha_lock": self.layers[self.active_layer].get("alpha_lock", False),
        }
    def _jittered(self, ctx):
        js = ctx.get("jitter_size", 0)
        jo = ctx.get("jitter_opacity", 0)
        if not js and not jo:
            return ctx
        c = dict(ctx)
        if js:
            f = 1 + (random.random() - 0.5) * 2 * js / 100
            c["size"] = max(1, int(ctx["size"] * f))
        if jo:
            f = 1 - random.random() * jo / 100
            na = max(0, int(ctx["alpha"] * f))
            c["alpha"] = na
            r, g, b, _ = ctx["color"]
            c["color"] = (r, g, b, na)
        return c
    def symmetry_points(self, cx, cy, mode):
        cx, cy = int(cx), int(cy)
        mx, my = self.workspace_width - 1 - cx, self.workspace_height - 1 - cy
        points = [(cx, cy)]
        if mode in ("Mirror X", "Both", "Radial 4", "Radial 8"):
            points.append((mx, cy))
        if mode in ("Mirror Y", "Both", "Radial 4", "Radial 8"):
            points.append((cx, my))
        if mode == "Radial 4":
            points.append((mx, my))
        if mode == "Radial 8":
            points.append((mx, my))
            mid1 = ((cx + mx) // 2, (cy + my) // 2)
            points.append(mid1)
            points.append((mid1[0], cy + (my - cy) // 2))
            points.append((cx + (mx - cx) // 2, mid1[1]))
            points.append((mid1[0], my - (my - cy) // 2))
            points.append((mx - (mx - cx) // 2, mid1[1]))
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
        if ctx["eraser"] and ctx.get("alpha_lock"):
            return None
        r, g, b, alpha = ctx["color"]
        layer = self.active_image()
        dirty = None
        if ctx["hardness"] >= 100 and ctx["mode"] == "Normal" \
                and ctx["alpha"] == 255 and not ctx["eraser"] \
                and not ctx.get("alpha_lock"):
            draw = ImageDraw.Draw(layer)
            fill = (r, g, b, alpha)
            size = ctx["size"]
            for px, py in self.symmetry_points(cx, cy, ctx["symmetry"]):
                bounds = self.stamp_bounds(px, py, size)
                if bounds is None:
                    continue
                cl, ct, cr, cb, _l, _t = bounds
                # PIL draws rectangle/ellipse inclusive of the end
                # coordinates, so the box must stop one pixel short to
                # cover exactly the size stamped — otherwise every dab
                # leaves a 1-px ghost row/column outside the dirty box
                # and the canvas slowly fills with stale crumbs.
                box = (cl, ct, cr - 1, cb - 1)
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
                if ctx.get("alpha_lock"):
                    scaled_alpha = ImageChops.multiply(scaled_alpha, crop.getchannel("A"))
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
    def apply_spray_stamp(self, cx, cy, ctx):
        if ctx["alpha"] == 0:
            return None
        layer = self.active_image()
        draw = ImageDraw.Draw(layer)
        size = ctx["size"]
        radius = size / 2.0
        strength = max(1, min(100, int(ctx["strength"])))
        count = int(8 + (strength / 100.0) * 34 * max(0.5, size / 8.0))
        color = ctx["color"]
        for _ in range(count):
            ang = random.uniform(0, math.tau)
            dist = random.uniform(0, radius)
            ox = int(cx + dist * math.cos(ang))
            oy = int(cy + dist * math.sin(ang))
            if 0 <= ox < self.workspace_width and 0 <= oy < self.workspace_height:
                if not ctx.get("alpha_lock") or layer.getpixel((ox, oy))[3] > 0:
                    draw.point((ox, oy), fill=color)
        lo_x = max(0, int(cx - radius))
        lo_y = max(0, int(cy - radius))
        hi_x = min(self.workspace_width, int(cx + radius) + 1)
        hi_y = min(self.workspace_height, int(cy + radius) + 1)
        return (lo_x, lo_y, hi_x, hi_y)
    def fast_stroke_segment(self, x0, y0, x1, y1):
        ctx = self._stroke_ctx
        layer = self.active_image()
        draw = ImageDraw.Draw(layer)
        r, g, b, alpha = ctx["color"]
        fill = (r, g, b, alpha)
        size = ctx["size"]
        dirty = None
        mode = ctx["symmetry"]
        starts = list(self.symmetry_points(x0, y0, mode))
        ends = list(self.symmetry_points(x1, y1, mode))
        for (sx, sy), (ex, ey) in zip(starts, ends):
            draw.line([(sx, sy), (ex, ey)], fill=fill, width=size)
            # rounded joints: same inclusive-endpoint fix as the brush
            # stamp so hard and soft brushes render the same width
            for jx, jy in ((sx, sy), (ex, ey)):
                bounds = self.stamp_bounds(jx, jy, size)
                if bounds is None:
                    continue
                cl, ct, cr, cb, _l, _t = bounds
                draw.ellipse((cl, ct, cr - 1, cb - 1), fill=fill)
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
            if ctx.get("alpha_lock"):
                sample.putalpha(ImageChops.multiply(sample.getchannel("A"), crop.getchannel("A")))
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
        if dodge:
            lut = [min(255, p + (255 - p) * amount // 255) for p in range(256)]
        else:
            lut = [max(0, p - p * amount // 255) for p in range(256)]
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            mask = full_mask.crop((sub_l, sub_t, sub_l + cr - cl, sub_t + cb - ct))
            crop = layer.crop((cl, ct, cr, cb))
            if ctx.get("alpha_lock"):
                mask = ImageChops.multiply(mask, crop.getchannel("A"))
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
            if ctx.get("alpha_lock"):
                mask = ImageChops.multiply(mask, original.getchannel("A"))
            layer.paste(Image.composite(blurred_core, original, mask), (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty
    def apply_sharpen_stamp(self, cx, cy, ctx):
        """Local unsharp mask inside the brush dab — the counterpart of
        the Blur tool, so details can be pulled back without selecting."""
        if ctx["alpha"] == 0 or ctx["strength"] == 0:
            return None
        layer = self.active_image()
        dirty = None
        radius = max(1, min(24, ctx["size"] // 10))
        amount = max(10, min(300, ctx["strength"] * 3))
        full_mask = self.get_alpha_mask(ctx["size"], ctx["hardness"],
                                        ctx["shape"], ctx["alpha"])
        pad = radius * 2
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            mask = full_mask.crop((sub_l, sub_t, sub_l + cr - cl, sub_t + cb - ct))
            ex0, ey0 = max(0, cl - pad), max(0, ct - pad)
            ex1, ey1 = min(self.workspace_width, cr + pad), min(self.workspace_height, cb + pad)
            extended = layer.crop((ex0, ey0, ex1, ey1))
            sharpened = extended.filter(ImageFilter.UnsharpMask(
                radius=radius, percent=amount, threshold=2))
            core = sharpened.crop((cl - ex0, ct - ey0, cr - ex0, cb - ey0))
            original = layer.crop((cl, ct, cr, cb))
            if ctx.get("alpha_lock"):
                mask = ImageChops.multiply(mask, original.getchannel("A"))
            layer.paste(Image.composite(core, original, mask), (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty
    def apply_saturation_stamp(self, cx, cy, ctx):
        """Local saturation boost; with the secondary button held the
        stroke desaturates instead (factor mirrored below 1.0)."""
        if ctx["alpha"] == 0 or ctx["strength"] == 0:
            return None
        layer = self.active_image()
        dirty = None
        sign = -1.0 if ctx.get("button") == 3 else 1.0
        factor = 1.0 + sign * (ctx["strength"] / 100.0) * 1.5
        full_mask = self.get_alpha_mask(ctx["size"], ctx["hardness"],
                                        ctx["shape"], ctx["alpha"])
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            mask = full_mask.crop((sub_l, sub_t, sub_l + cr - cl, sub_t + cb - ct))
            original = layer.crop((cl, ct, cr, cb))
            rgb = original.convert("RGB")
            h, s, v = rgb.convert("HSV").split()
            s = s.point(lambda p, f=factor: max(0, min(255, int(p * f))))
            boosted = Image.merge("HSV", (h, s, v)).convert("RGB").convert("RGBA")
            boosted.putalpha(original.getchannel("A"))
            if ctx.get("alpha_lock"):
                mask = ImageChops.multiply(mask, original.getchannel("A"))
            layer.paste(Image.composite(boosted, original, mask), (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty
    def apply_liquify_stamp(self, cx, cy, ctx):
        """Warp brush: displaces pixels along the drag direction inside
        the dab, so lines and edges can be bent like wet paint. Uses an
        affine resample of an extended crop composited through the soft
        mask; the per-dab displacement is the movement since the previous
        dab, amplified by the strength slider."""
        if ctx["alpha"] == 0 or ctx["strength"] == 0:
            return None
        layer = self.active_image()
        dirty = None
        size = ctx["size"]
        full_mask = self.get_alpha_mask(size, ctx["hardness"], ctx["shape"],
                                         ctx["alpha"])
        prev = getattr(self, "_liquify_prev", None) or (cx, cy)
        dx, dy = cx - prev[0], cy - prev[1]
        self._liquify_prev = (cx, cy)
        if dx == 0 and dy == 0:
            return None
        gain = 1.0 + ctx["strength"] / 20.0
        sx, sy = dx * gain, dy * gain
        pad = size
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            mask = full_mask.crop((sub_l, sub_t, sub_l + cr - cl, sub_t + cb - ct))
            ex0, ey0 = max(0, cl - pad), max(0, ct - pad)
            ex1 = min(self.workspace_width, cr + pad)
            ey1 = min(self.workspace_height, cb + pad)
            extended = layer.crop((ex0, ey0, ex1, ey1))
            # sample input at (x - sx, y - sy): content shifts by (+sx, +sy)
            shifted = extended.transform(
                extended.size, Image.AFFINE,
                (1, 0, -sx, 0, 1, -sy),
                resample=RESAMPLE_BILINEAR)
            core = shifted.crop((cl - ex0, ct - ey0, cr - ex0, cb - ey0))
            original = layer.crop((cl, ct, cr, cb))
            if ctx.get("alpha_lock"):
                mask = ImageChops.multiply(mask, original.getchannel("A"))
            layer.paste(Image.composite(core, original, mask), (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty
    def apply_pinch_stamp(self, cx, cy, ctx):
        """Pinch / bulge brush: rescales the region around the dab center
        and composites it back through the soft mask. Left-drag pinches
        pixels inward, right-drag bulges them outward."""
        if ctx["alpha"] == 0 or ctx["strength"] == 0:
            return None
        layer = self.active_image()
        dirty = None
        size = ctx["size"]
        full_mask = self.get_alpha_mask(size, ctx["hardness"], ctx["shape"],
                                         ctx["alpha"])
        amount = ctx["strength"] / 150.0
        factor = (1.0 - amount) if ctx.get("button") != 3 else (1.0 + amount)
        factor = max(0.55, min(1.55, factor))
        pad = size
        for cl, ct, cr, cb, sub_l, sub_t in self._stamp_geometry(cx, cy, ctx):
            mask = full_mask.crop((sub_l, sub_t, sub_l + cr - cl, sub_t + cb - ct))
            ex0, ey0 = max(0, cl - pad), max(0, ct - pad)
            ex1 = min(self.workspace_width, cr + pad)
            ey1 = min(self.workspace_height, cb + pad)
            extended = layer.crop((ex0, ey0, ex1, ey1))
            ew, eh = extended.size
            local_cx = cl - ex0 + (cr - cl) / 2.0
            local_cy = ct - ey0 + (cb - ct) / 2.0
            sw = max(1, int(ew * factor))
            sh = max(1, int(eh * factor))
            scaled = extended.resize((sw, sh), RESAMPLE_BILINEAR)
            rebased = extended.copy()
            rebased.paste(scaled, (int(local_cx - sw / 2), int(local_cy - sh / 2)))
            core = rebased.crop((cl - ex0, ct - ey0, cr - ex0, cb - ey0))
            original = layer.crop((cl, ct, cr, cb))
            if ctx.get("alpha_lock"):
                mask = ImageChops.multiply(mask, original.getchannel("A"))
            layer.paste(Image.composite(core, original, mask), (cl, ct))
            dirty = union_boxes(dirty, (cl, ct, cr, cb))
        return dirty
    def apply_pencil_stamp(self, cx, cy, ctx):
        """Pencil engine: one continuous hard line per segment.
        Unlike the brush (a chain of soft round dabs blended through an
        alpha mask), the pencil draws a single line from the last
        position to the current point, width = size, with a square cap
        at the moving end only — so the stroke looks drawn, not stamped.
        """
        if ctx["alpha"] == 0:
            return None
        if ctx.get("eraser") and ctx.get("alpha_lock"):
            return None
        r, g, b, alpha = ctx["color"]
        layer = self.active_image()
        # blend modes other than Normal (and alpha lock) go through a
        # composited stamp — same rule as the brush engine — instead of
        # a plain RGBA draw that ignores the blend mode
        composited = (ctx.get("alpha_lock")
                      or (ctx["mode"] != "Normal" and not ctx.get("eraser")))
        draw = None if composited else ImageDraw.Draw(layer, "RGBA")
        fill = (r, g, b, alpha)
        size = ctx["size"]
        half = (size - 1) / 2.0
        lx, ly = self.last_x, self.last_y
        starts = list(self.symmetry_points(lx, ly, ctx["symmetry"]))
        ends = list(self.symmetry_points(cx, cy, ctx["symmetry"]))
        dirty = None
        for (sx, sy), (px, py) in zip(starts, ends):
            if not composited:
                draw.line([(sx, sy), (px, py)], fill=fill, width=size)
                # cap only at the moving end: covers the pixel gap where
                # the next segment starts, without double-stamping it
                cl = int(px - half)
                ct = int(py - half)
                draw.rectangle((cl, ct, cl + size - 1, ct + size - 1), fill=fill)
                x0 = min(sx, px) - size
                y0 = min(sy, py) - size
                x1 = max(sx, px) + size + 1
                y1 = max(sy, py) + size + 1
                dirty = union_boxes(dirty, (x0, y0, x1, y1))
                continue
            # composited path: draw the segment into a local stamp, then
            # combine it with the layer by the active rules —
            # alpha lock: multiply coverage with the layer's alpha;
            # blend mode: blend RGB per-pixel, keep the line's coverage
            x0 = int(min(sx, px) - size)
            y0 = int(min(sy, py) - size)
            x1 = int(max(sx, px) + size + 1)
            y1 = int(max(sy, py) + size + 1)
            x0, y0 = max(0, x0), max(0, y0)
            x1 = min(self.workspace_width, x1)
            y1 = min(self.workspace_height, y1)
            if x1 <= x0 or y1 <= y0:
                continue
            stamp = Image.new("RGBA", (x1 - x0, y1 - y0), (0, 0, 0, 0))
            sdraw = ImageDraw.Draw(stamp)
            lx0, ly0 = sx - x0, sy - y0
            sdraw.line([(lx0, ly0), (px - x0, py - y0)], fill=fill, width=size)
            cl = int(px - half) - x0
            ct = int(py - half) - y0
            sdraw.rectangle((cl, ct, cl + size - 1, ct + size - 1), fill=fill)
            crop = layer.crop((x0, y0, x1, y1))
            if ctx.get("alpha_lock"):
                stamp.putalpha(ImageChops.multiply(stamp.getchannel("A"),
                                                    crop.getchannel("A")))
                crop.alpha_composite(stamp)
            else:
                coverage = stamp.getchannel("A")
                blended = self.blend_rgb(crop.convert("RGB"),
                                         stamp.convert("RGB"), ctx["mode"])
                out = blended.convert("RGBA")
                out.putalpha(coverage)
                crop.alpha_composite(out)
            layer.paste(crop, (x0, y0))
            dirty = union_boxes(dirty, (x0, y0, x1, y1))
        if dirty:
            x0, y0, x1, y1 = dirty
            dirty = (max(0, x0), max(0, y0),
                     min(self.workspace_width, x1),
                     min(self.workspace_height, y1))
        return dirty
    def stamp_at(self, cx, cy, ctx):
        tool = ctx.get("tool", "Brush")
        if ctx.get("clone"):
            return self.apply_clone_stamp(cx, cy, ctx)
        if tool == "Pencil":
            return self.apply_pencil_stamp(cx, cy, ctx)
        if tool == "Smudge":
            return self.apply_smudge_stamp(cx, cy, ctx)
        if tool == "Dodge":
            return self.apply_dodge_burn_stamp(cx, cy, ctx, True)
        if tool == "Burn":
            return self.apply_dodge_burn_stamp(cx, cy, ctx, False)
        if tool == "Blur":
            return self.apply_blur_stamp(cx, cy, ctx)
        if tool == "Sharpen":
            return self.apply_sharpen_stamp(cx, cy, ctx)
        if tool == "Saturation":
            return self.apply_saturation_stamp(cx, cy, ctx)
        if tool == "Liquify":
            return self.apply_liquify_stamp(cx, cy, ctx)
        if tool == "Pinch":
            return self.apply_pinch_stamp(cx, cy, ctx)
        if tool == "Spray":
            return self.apply_spray_stamp(cx, cy, ctx)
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
            dirty = union_boxes(dirty, self.stamp_at(x, y, self._jittered(ctx)))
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
    def _flush_stroke(self, final=False):
        self._stroke_timer = None
        if self._stroke_ctx is None:
            self._pending_stroke = []
            self._cr_tail = None
            return
        samples = self._pending_stroke or []
        self._pending_stroke = []
        ctx = self._stroke_ctx
        smoothing = max(0, min(100, int(self.smooth_var.get()))) / 100.0
        k = 1.0 - 0.85 * smoothing
        # smooth-stroke pipeline: input EMA (kept as floats — rounding to
        # the integer grid each sample was one source of kinks), then a
        # Catmull-Rom spline through the samples instead of straight
        # chords. The last two samples stay in _cr_tail as curve context,
        # so segments stay exact across flushes and are flushed at release.
        pts = list(self._cr_tail or [])
        for raw_x, raw_y in samples:
            if smoothing > 0 and self.smooth_x is not None:
                nx = self.smooth_x + (raw_x - self.smooth_x) * k
                ny = self.smooth_y + (raw_y - self.smooth_y) * k
            else:
                nx, ny = float(raw_x), float(raw_y)
            self.smooth_x, self.smooth_y = nx, ny
            pts.append((nx, ny))
        if not pts:
            return
        if final:
            if len(pts) == 1:
                pts.append(pts[-1])
            pts.append(pts[-1])          # flush the held tail segment
            self._cr_tail = None
        else:
            self._cr_tail = pts[-3:] if len(pts) >= 3 else pts
        dirty = None
        try:
            n = len(pts)
            for i in range(1, max(1, n - 2)):
                seg = self._draw_spline_segment(pts[i - 1], pts[i],
                                                pts[i + 1],
                                                pts[i + 2] if i + 2 < n
                                                else pts[i + 1], ctx)
                dirty = union_boxes(dirty, seg)
            if pts:
                self.last_x = int(round(pts[-1][0]))
                self.last_y = int(round(pts[-1][1]))
        except Exception:
            # error mid-stroke: restore the previous state and bail out
            self.abort_stroke()
            return
        if dirty:
            self.queue_display_update(dirty)
    def _draw_spline_segment(self, p0, p1, p2, p3, ctx):
        """Draw the Catmull-Rom arc p1->p2 in small sub-chords, so dabs
        follow the curve at the stroke's own spacing instead of joining
        the raw samples with straight lines."""
        chord = math.hypot(p2[0] - p1[0], p2[1] - p1[1])
        if chord < 0.01:
            return None
        sub = max(2.5, float(ctx.get("spacing", 4)))
        steps = max(2, min(MAX_STAMPS_PER_EVENT, int(math.ceil(chord / sub))))
        dirty = None
        prev = p1
        for i in range(1, steps + 1):
            x, y = catmull_rom(p0, p1, p2, p3, i / steps)
            dirty = union_boxes(dirty, self.stroke_segment(
                prev[0], prev[1], x, y, ctx))
            prev = (x, y)
        return dirty
    def _poll_pointer(self):
        self._pointer_poll = None
        if self._stroke_ctx is None:
            return
        try:
            px = self.canvas.winfo_pointerx() - self.canvas.winfo_rootx()
            py = self.canvas.winfo_pointery() - self.canvas.winfo_rooty()
        except tk.TclError:
            return
        if 0 <= px < self.canvas.winfo_width() \
                and 0 <= py < self.canvas.winfo_height():
            x = int(round(self.canvas.canvasx(px) / self.zoom))
            y = int(round(self.canvas.canvasy(py) / self.zoom))
            x = max(0, min(self.workspace_width - 1, x))
            y = max(0, min(self.workspace_height - 1, y))
            self._schedule_stroke(x, y)
        try:
            delay = max(1, int(self.frame_delay_var.get()))
        except (ValueError, tk.TclError):
            delay = 16
        self._pointer_poll = self.root.after(delay, self._poll_pointer)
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
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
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
    # ------------------------------------------------------------------
    # MS Paint style TEXT TOOL
    # ------------------------------------------------------------------
    def _text_tk_font(self):
        return tkfont.Font(family=self.text_family_var.get(),
                           size=max(4, int(self.font_size_var.get())),
                           weight="bold" if self.text_bold_var.get() else "normal",
                           slant="italic" if self.text_italic_var.get() else "roman",
                           underline=self.text_underline_var.get(),
                           overstrike=self.text_strike_var.get())
    def apply_text_style(self):
        if self.text_widget is not None:
            try:
                self.text_widget.configure(
                    font=self._text_tk_font(),
                    fg=self.current_color,
                    insertbackground=self.current_color,
                    bg="#ffffff" if not self.text_transparent_var.get() else "#f0f0f0")
            except tk.TclError:
                pass
        for key, btn in self.text_style_buttons.items():
            on = {"B": self.text_bold_var.get(), "I": self.text_italic_var.get(),
                  "U": self.text_underline_var.get(), "S": self.text_strike_var.get()}.get(key, False)
            btn.configure(bg=ACCENT if on else PANEL, fg="#ffffff" if on else TEXT)
    def toggle_text_style(self, key):
        var = {"B": self.text_bold_var, "I": self.text_italic_var,
               "U": self.text_underline_var, "S": self.text_strike_var}[key]
        var.set(not var.get())
        self.apply_text_style()
    def _begin_text_edit(self, box):
        x0, y0, x1, y1 = box
        z = self.zoom
        win_w = max(24, int((x1 - x0) * z))
        win_h = max(18, int((y1 - y0) * z))
        bgc = "#ffffff" if not self.text_transparent_var.get() else "#f0f0f0"
        try:
            tw = tk.Text(self.canvas, wrap="word", bd=0, relief="flat",
                         font=self._text_tk_font(), fg=self.current_color,
                         insertbackground=self.current_color, bg=bgc,
                         padx=4, pady=4, highlightthickness=0)
        except tk.TclError:
            return
        self.text_widget = tw
        self.text_box = box
        self.text_editing = True
        try:
            self.text_win_id = self.canvas.create_window(
                int(x0 * z), int(y0 * z), anchor="nw",
                width=win_w, height=win_h, window=tw)
            self.canvas.create_rectangle(int(x0 * z) - 1, int(y0 * z) - 1,
                                         int(x1 * z) + 1, int(y1 * z) + 1,
                                         outline="#00a8ff", width=1, dash=(4, 2),
                                         tags=("text_frame",))
            tw.focus_set()
        except tk.TclError:
            self.cancel_text_edit()
    def cancel_text_edit(self):
        if not self.text_editing:
            return
        tw = self.text_widget
        winid = self.text_win_id
        self.text_editing = False
        self.text_widget = None
        self.text_box = None
        self.text_win_id = None
        try:
            self.canvas.delete("text_frame")
        except tk.TclError:
            pass
        if winid is not None:
            try:
                self.canvas.delete(winid)
            except tk.TclError:
                pass
        try:
            if tw is not None:
                tw.destroy()
        except Exception:
            pass
        self.update_status()
    def commit_text(self):
        if not self.text_editing or self._committing_text:
            return
        self._committing_text = True
        try:
            tw = self.text_widget
            box = self.text_box
            winid = self.text_win_id
            content = tw.get("1.0", "end-1c") if tw is not None else ""
            self.text_editing = False
            self.text_widget = None
            self.text_box = None
            self.text_win_id = None
            try:
                self.canvas.delete("text_frame")
            except tk.TclError:
                pass
            if winid is not None:
                try:
                    self.canvas.delete(winid)
                except tk.TclError:
                    pass
            try:
                if tw is not None:
                    tw.destroy()
            except Exception:
                pass
            if not content.strip() or box is None:
                return
            self.render_text_to_layer(content, box)
        finally:
            self._committing_text = False
    def render_text_to_layer(self, content, box):
        if self.active_layer_locked():
            return
        x0, y0, x1, y1 = box
        width = max(1, x1 - x0)
        fam = self.text_family_var.get()
        size = max(4, int(self.font_size_var.get()))
        bold = self.text_bold_var.get()
        italic = self.text_italic_var.get()
        fpath = font_file_for(fam, bold, italic)
        if fpath is None:
            fpath = (font_file_for("Arial") or font_file_for("DejaVu Sans")
                     or font_file_for("Liberation Sans") or "arial.ttf")
        try:
            font = ImageFont.truetype(fpath, size)
        except Exception:
            font = ImageFont.load_default()
        lines = []
        for para in content.split("\n"):
            if para == "":
                lines.append("")
                continue
            words = para.split(" ")
            cur = ""
            for wrd in words:
                trial = (cur + " " + wrd).strip() if cur else wrd
                if font.getlength(trial) <= width or not cur:
                    cur = trial
                else:
                    lines.append(cur)
                    cur = wrd
            lines.append(cur)
        if not lines:
            lines = [""]
        ascent, descent = font.getmetrics()
        lh = ascent + descent + 2
        self.save_history("Add Text")
        layer = self.detach_active()
        draw = ImageDraw.Draw(layer)
        if not self.text_transparent_var.get():
            try:
                bgc = ImageColor.getcolor(self.text_bg_var.get(), "RGB")
            except Exception:
                bgc = (255, 255, 255)
            draw.rectangle((x0, y0, x1, y1), fill=bgc + (255,))
        r, g, b, _ = ImageColor.getcolor(self.current_color, "RGBA")
        fg = (r, g, b, 255)
        th = max(1, size // 14)
        y = y0 + 2
        for line in lines:
            lw = font.getlength(line)
            draw.text((x0 + 2, y), line, font=font, fill=fg)
            if self.text_underline_var.get():
                draw.rectangle((x0 + 2, y + ascent + 2, x0 + 2 + lw, y + ascent + 2 + th),
                               fill=fg)
            if self.text_strike_var.get():
                sy = y + ascent - int(size * 0.32)
                draw.rectangle((x0 + 2, sy, x0 + 2 + lw, sy + th), fill=fg)
            y += lh
        dirty = (max(0, x0 - 2), max(0, y0 - 2),
                 min(self.workspace_width, x1 + 2), min(self.workspace_height, y1 + 2))
        self.update_display_region(dirty)
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()
    def select_tool(self, tool):
        if self.text_editing and tool != "Text":
            self.commit_text()
        if self._mc_snapshot is not None:
            self._mc_cancel()
        if tool == "Eyedropper" and self.current_tool != "Eyedropper":
            self.tool_before_picker = self.current_tool
        self.current_tool = tool
        for name, button in self.tool_buttons.items():
            active = name == tool
            button.configure(bg=ACCENT if active else PANEL,
                             activebackground=ACCENT if active else HEADER)
            icons = self._tool_icons.get(name)
            if icons:
                button.configure(image=icons[1] if active else icons[0])
        self.build_tool_options()
        self.update_status()
    def active_image(self):
        layer = self.layers[self.active_layer]
        image = layer["image"]
        if isinstance(image, LazyLayerImage):
            # drawing mutates in place: detach from shared history first
            layer["image"] = image.unwrap()
        return layer["image"]
    def detach_active(self):
        """Private copy of the active layer's buffer — mutations can no
        longer corrupt the buffers shared with undo history."""
        img = self.active_image().copy()
        self.layers[self.active_layer]["image"] = img
        return img
    def start_paint(self, event):
        self.flush_display_now()
        button = event.num if event.num in (1, 3) else 1
        self.stroke_button = button
        self.update_cursor(event)
        x, y = self.canvas_to_image(event)
        self.last_mouse_image = (x, y)
        if self.text_editing and self.current_tool != "Text":
            self.commit_text()
        if self.current_tool == "Pan":
            self.canvas.scan_mark(event.x, event.y)
            self.start_x = 0
            return "break"
        if self.current_tool == "Zoom":
            self.set_zoom(self.zoom * (1.25 if button == 1 else 1 / 1.25))
            return "break"
        if self.current_tool in PAINT_TOOLS \
                and not self.layers[self.active_layer].get("visible", True):
            # painting on a hidden layer committed invisible pixels —
            # shapes "never appeared". Block it with a clear message.
            self.status_label.configure(
                text="Layer is hidden — turn the eye icon back on to paint.")
            return "break"
        if self.current_tool == "Move":
            if self.active_layer_locked():
                self.status_label.configure(text="Layer is locked — unlock it to edit.")
                return "break"
            return self.start_move(x, y, button)
        if self.current_tool == "Gradient":
            if self.active_layer_locked():
                self.status_label.configure(text="Layer is locked — unlock it to edit.")
                return "break"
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
        if self.current_tool == "Text":
            if self.text_editing:
                self.commit_text()
            if self.active_layer_locked():
                self.status_label.configure(text="Layer is locked — unlock it to edit.")
                return "break"
            self.text_dragging = True
            self.select_start = (x, y)
            self.start_x = x
            self.start_y = y
            self.canvas.delete("text_preview")
            return "break"
        if self.current_tool in MULTICLICK_TOOLS:
            if self.active_layer_locked():
                self.status_label.configure(text="Layer is locked — unlock it to edit.")
                return "break"
            return self.handle_multiclick_start(x, y, button)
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
        if self.current_tool == "Fill Bucket":
            return self.fill_bucket(x, y, button)
        stroke_tools = STAMP_TOOLS + SHAPE_TOOLS
        if self.current_tool not in stroke_tools:
            return "break" if button == 3 else None
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
            return "break"
        old = self.active_image()
        self.snapshot = old
        self.snapshot_layer = self.active_layer
        self.layers[self.active_layer]["image"] = old.copy()
        self.start_x = self.last_x = x
        self.start_y = self.last_y = y
        self.smooth_x = self.smooth_y = None
        # spline context: duplicate start point so the curve begins there
        self._cr_tail = [(float(x), float(y)), (float(x), float(y))]
        self._pending_stroke = []
        self._stroke_ctx = self.make_stroke_ctx(button)
        ctx = self._stroke_ctx
        self._liquify_prev = (int(x), int(y))  # warp brushes: per-dab delta
        # the fast path draws a plain colored line — only the Brush may
        # use it. Every other stamp tool (Smudge, Dodge, Burn, Blur,
        # Sharpen, Saturation, Spray) and the Pencil have their own
        # stamp engines; the old condition let them fall into the fast
        # path at default settings and PAINT raw color over the layer
        # instead of smudging/dodging/blurring.
        self._fast_line = (ctx["tool"] == "Brush"
                           and ctx["hardness"] >= 100 and ctx["mode"] == "Normal"
                           and ctx["alpha"] == 255 and not ctx["eraser"]
                           and not ctx["clone"] and ctx["shape"] == "Round"
                           and not ctx.get("alpha_lock"))
        if self.current_tool in STAMP_TOOLS:
            # live pointer sampling: X11 coalesces motion events while the
            # loop is busy, and each gap becomes a straight chord — poll
            # the real pointer every frame for uniform samples
            if self._pointer_poll is None:
                self._pointer_poll = self.root.after(1, self._poll_pointer)
            if self.current_tool == "Pencil":
                # first dab: mark the start point with a square pencil dot
                # (no line yet — a line needs a previous position); the
                # dot goes through the same blend/alpha-lock rules as the
                # rest of the stroke (draw a zero-length line = the dot)
                dirty = self.apply_pencil_stamp(x, y, ctx)
                if dirty:
                    self.queue_display_update(dirty)
            else:
                dirty = self.stamp_at(x, y, ctx)
                if dirty:
                    self.queue_display_update(dirty)
        return "break" if button == 3 else None
    def handle_multiclick_start(self, x, y, button):
        if self._mc_snapshot is None:
            self._mc_snapshot = self.active_image()
            self._mc_layer = self.active_layer
            self.layers[self.active_layer]["image"] = self._mc_snapshot.copy()
            self._mc_points = []
        if button == 3:
            if self.current_tool == "Polygon":
                self.finish_polygon()
            else:
                self._mc_cancel()
            return "break"
        if self.current_tool == "Polygon":
            pts = self._mc_points
            if pts and math.hypot(x - pts[0][0], y - pts[0][1]) < 10:
                self.finish_polygon()
                return "break"
            pts.append((x, y))
            self.draw_multiclick_preview()
        else:
            pts = self._mc_points
            pts.append((x, y))
            self.draw_multiclick_preview()
            if len(pts) >= 3:
                self.finish_curve()
        return "break"
    def draw_multiclick_preview(self):
        self.canvas.delete("multiclick_preview")
        pts = self._mc_points or []
        if not pts:
            return
        coords = []
        for px, py in pts:
            coords.extend((px * self.zoom, py * self.zoom))
        if len(coords) >= 4:
            self.canvas.create_line(*coords, fill="#ffffff", width=1,
                                    dash=(3, 3), tags=("multiclick_preview",))
            if self.current_tool == "Polygon" and len(pts) >= 3:
                self.canvas.create_line(coords[-2], coords[-1],
                                        coords[0], coords[1],
                                        fill="#ffffff", width=1, dash=(3, 3),
                                        tags=("multiclick_preview",))
        else:
            # single clicked point: a line needs 4+ coordinates, so mark
            # the first vertex with a small dot instead (crashed with
            # TclError "wrong # coordinates" before)
            x, y = coords
            self.canvas.create_oval(x - 2, y - 2, x + 2, y + 2,
                                    outline="#ffffff", width=1,
                                    tags=("multiclick_preview",))
        self.raise_overlays()
    def _mc_finish(self, description):
        if self._mc_snapshot is not None:
            state = self.capture_state(light=False)
            state["layers"][self._mc_layer]["image"] = self._mc_snapshot
            self.push_state(state, description)
        self._mc_cleanup()
    def _mc_cleanup(self):
        self._mc_snapshot = None
        self._mc_layer = None
        self._mc_points = None
        if hasattr(self, "canvas"):
            self.canvas.delete("multiclick_preview")
    def _mc_cancel(self):
        if self._mc_snapshot is not None:
            self.layers[self._mc_layer]["image"] = self._mc_snapshot.copy()
            self.queue_display_update((0, 0, self.workspace_width, self.workspace_height))
            self.flush_display_now()
            self.update_layer_thumbnail()
            self.update_layer_highlight()
        self._mc_cleanup()
    def _stamp_overlay(self, overlay, alpha, box):
        """Composite a finished shape overlay onto the active layer,
        applying opacity, alpha lock and the selection mask."""
        x0, y0, x1, y1 = box
        if alpha < 255:
            overlay.putalpha(overlay.getchannel("A").point(
                lambda p, k=alpha: p * k // 255))
        layer = self.active_image()
        if self.layers[self.active_layer].get("alpha_lock", False):
            la = layer.crop(box).getchannel("A")
            overlay.putalpha(ImageChops.multiply(overlay.getchannel("A"), la))
        if self.selection_mask is not None:
            sm = self.selection_mask.crop(box)
            overlay.putalpha(ImageChops.multiply(overlay.getchannel("A"), sm))
        layer.alpha_composite(overlay, (x0, y0))
        return box
    def _composite_free_shape(self, pts):
        """Polygon drawn through the overlay engine (see commit_shape)."""
        width = max(1, int(self.brush_size))
        margin = width + 2
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        x0 = max(0, int(min(xs) - margin))
        y0 = max(0, int(min(ys) - margin))
        x1 = min(self.workspace_width, int(max(xs) + margin + 1))
        y1 = min(self.workspace_height, int(max(ys) + margin + 1))
        if x1 <= x0 or y1 <= y0:
            return None
        overlay = Image.new("RGBA", (x1 - x0, y1 - y0), (0, 0, 0, 0))
        d = ImageDraw.Draw(overlay)
        r, g, b, alpha = self.get_draw_color()
        solid = (r, g, b, 255)
        ipoly = [(px - x0, py - y0) for px, py in pts]
        if self.fill_var.get() == "Filled":
            d.polygon(ipoly, fill=solid)
        else:
            try:
                d.polygon(ipoly, outline=solid, width=width)
            except TypeError:
                d.polygon(ipoly, outline=solid)
        return self._stamp_overlay(overlay, alpha, (x0, y0, x1, y1))
    def _composite_polyline(self, points):
        """Polyline (curve) drawn through the overlay engine."""
        width = max(1, int(self.brush_size))
        margin = width + 2
        xs = [p[0] for p in points]
        ys = [p[1] for p in points]
        x0 = max(0, int(min(xs) - margin))
        y0 = max(0, int(min(ys) - margin))
        x1 = min(self.workspace_width, int(max(xs) + margin + 1))
        y1 = min(self.workspace_height, int(max(ys) + margin + 1))
        if x1 <= x0 or y1 <= y0:
            return None
        overlay = Image.new("RGBA", (x1 - x0, y1 - y0), (0, 0, 0, 0))
        d = ImageDraw.Draw(overlay)
        r, g, b, alpha = self.get_draw_color()
        solid = (r, g, b, 255)
        line = [(px - x0, py - y0) for px, py in points]
        try:
            d.line(line, fill=solid, width=width, joint="curve")
        except Exception:
            d.line(line, fill=solid, width=width)
        return self._stamp_overlay(overlay, alpha, (x0, y0, x1, y1))
    def finish_polygon(self):
        pts = self._mc_points or []
        if len(pts) < 3:
            self._mc_cancel()
            return
        self._mc_finish("Polygon")
        dirty = self._composite_free_shape(pts)
        if dirty:
            self.update_display_region(dirty)
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()
    def finish_curve(self):
        pts = self._mc_points or []
        if len(pts) < 3:
            self._mc_cancel()
            return
        self._mc_finish("Curve")
        bezier = quadratic_bezier_points(pts[0], pts[1], pts[2], 48)
        dirty = self._composite_polyline(bezier)
        if dirty:
            self.update_display_region(dirty)
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()
    def paint(self, event):
        self.update_cursor(event)
        if self.current_tool == "Pan":
            if self.start_x is not None:
                self.canvas.scan_dragto(event.x, event.y, gain=1)
            return "break"
        raw_x, raw_y = self.canvas_to_image(event)
        self.last_mouse_image = (raw_x, raw_y)
        if self.current_tool in MULTICLICK_TOOLS:
            return "break"
        if self.text_dragging and self.select_start is not None:
            self.canvas.delete("text_preview")
            sx, sy = self.select_start
            self.canvas.create_rectangle(sx * self.zoom, sy * self.zoom,
                                         raw_x * self.zoom, raw_y * self.zoom,
                                         outline="#00ff88", width=1, dash=(5, 3),
                                         tags=("text_preview",))
            return "break"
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
        if self.current_tool in MULTICLICK_TOOLS:
            return "break"
        if self._pointer_poll is not None:
            try:
                self.root.after_cancel(self._pointer_poll)
            except tk.TclError:
                pass
            self._pointer_poll = None
        if self._stroke_timer is not None:
            try:
                self.root.after_cancel(self._stroke_timer)
            except tk.TclError:
                pass
            self._stroke_timer = None
        if self._pending_stroke:
            # drain samples that arrived after the last periodic flush
            self._flush_stroke()
        self._pending_stroke = None
        self.flush_display_now()
        if self.current_tool == "Pan":
            self.start_x = None
            return "break"
        x, y = self.canvas_to_image(event)
        self.last_mouse_image = (x, y)
        if self.text_dragging:
            tx, ty = self.canvas_to_image(event)
            sx, sy = self.select_start
            x0, y0 = min(sx, tx), min(sy, ty)
            x1, y1 = max(sx, tx) + 1, max(sy, ty) + 1
            if x1 - x0 < 12 or y1 - y0 < 8:
                x0, y0 = sx - 90, sy - 30
                x1, y1 = sx + 90, sy + 30
            x0 = max(0, x0); y0 = max(0, y0)
            x1 = min(self.workspace_width, x1); y1 = min(self.workspace_height, y1)
            self.canvas.delete("text_preview")
            self.text_dragging = False
            self.select_start = None
            self.start_x = self.start_y = None
            self._begin_text_edit((x0, y0, x1, y1))
            return "break"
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
            # finish the spline cleanly through the exact release point
            self._flush_stroke(final=True)
            self.save_history_from_snapshot(self.current_tool)
            self.update_layer_thumbnail()
            self.update_layer_highlight()
        elif shape_like:
            self.save_history_from_snapshot(self.current_tool)
            if self.preview_id:
                self.canvas.delete(self.preview_id)
                self.preview_id = None
            self.canvas.delete("shape_preview_extra")
            ex, ey = x, y
            if bool(event.state & SHIFT_MASK):
                dx = x - self.start_x
                dy = y - self.start_y
                m = max(abs(dx), abs(dy))
                ex = self.start_x + (1 if dx >= 0 else -1) * m
                ey = self.start_y + (1 if dy >= 0 else -1) * m
            dirty = self.commit_shape(self.current_tool, self.start_x,
                                      self.start_y, ex, ey)
            if dirty:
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
        if getattr(self, "_shape_commit_hint", None):
            self.status_label.configure(text=self._shape_commit_hint)
            self._shape_commit_hint = None
        return "break"
    def commit_shape(self, kind, sx, sy, ex, ey):
        """Draw a shape through a transparent overlay composited onto the
        active layer. Honors the opacity/alpha sliders, the alpha lock and
        the active selection. The old code drew with ImageDraw directly,
        which REPLACED pixels (a 50%-opacity shape punched hard alpha
        holes) and ignored the selection entirely. All shapes now go
        through one code path."""
        width = max(1, int(self.brush_size))
        margin = width + 2
        bx0, by0 = min(sx, ex) - margin, min(sy, ey) - margin
        bx1, by1 = max(sx, ex) + 1 + margin, max(sy, ey) + 1 + margin
        x0, y0 = max(0, int(bx0)), max(0, int(by0))
        x1 = min(self.workspace_width, int(bx1))
        y1 = min(self.workspace_height, int(by1))
        if x1 <= x0 or y1 <= y0:
            return None
        overlay = Image.new("RGBA", (x1 - x0, y1 - y0), (0, 0, 0, 0))
        d = ImageDraw.Draw(overlay)
        r, g, b, alpha = self.get_draw_color()
        solid = (r, g, b, 255)
        filled = self.fill_var.get() == "Filled"
        def P(px, py):
            return (px - x0, py - y0)
        def poly(pts):
            if filled:
                d.polygon(pts, fill=solid)
            else:
                try:
                    d.polygon(pts, outline=solid, width=width)
                except TypeError:
                    d.polygon(pts, outline=solid)
        if kind == "Line":
            d.line([P(sx, sy), P(ex, ey)], fill=solid, width=width)
        elif kind == "Arrow":
            d.line([P(sx, sy), P(ex, ey)], fill=solid, width=width)
            head = arrow_head(sx, sy, ex, ey, max(10, width * 3))
            d.polygon([P(px, py) for px, py in head], fill=solid)
        else:
            left, top = P(min(sx, ex), min(sy, ey))
            right, bottom = P(max(sx, ex) + 1, max(sy, ey) + 1)
            box = (left, top, right, bottom)
            cx, cy = (left + right - 1) / 2.0, (top + bottom - 1) / 2.0
            w, h = max(1, right - left), max(1, bottom - top)
            if kind == "Rectangle":
                (d.rectangle(box, fill=solid) if filled
                 else d.rectangle(box, outline=solid, width=width))
            elif kind == "Ellipse":
                (d.ellipse(box, fill=solid) if filled
                 else d.ellipse(box, outline=solid, width=width))
            elif kind == "Rounded Rectangle":
                radius = max(4, min(abs(ex - sx), abs(ey - sy)) // 4)
                try:
                    if filled:
                        d.rounded_rectangle(box, radius=radius, fill=solid)
                    else:
                        d.rounded_rectangle(box, radius=radius,
                                            outline=solid, width=width)
                except Exception:
                    (d.rectangle(box, fill=solid) if filled
                     else d.rectangle(box, outline=solid, width=width))
            elif kind == "Triangle":
                poly([P((sx + ex) / 2.0, min(sy, ey)),
                      P(max(sx, ex) + 1, max(sy, ey) + 1),
                      P(min(sx, ex), max(sy, ey) + 1)])
            elif kind == "Diamond":
                # these generators already work in overlay-local coords
                # (cx/cy are local) — no P() offset, or the shape lands
                # off-canvas
                poly(diamond_points(cx, cy, w / 2.0, h / 2.0))
            elif kind == "Hexagon":
                poly(regular_polygon(cx, cy, max(w, h) / 2.0, 6))
            elif kind == "Pentagon":
                poly(regular_polygon(cx, cy, max(w, h) / 2.0, 5))
            elif kind == "Cross":
                half = min(w, h) / 2.0
                thick = max(4.0, min(w, h) * 0.34)
                poly(cross_points(cx, cy, half, thick))
            elif kind == "Moon":
                # crescent: full circle with an offset circle punched out
                # (drawing (0,0,0,0) on the overlay resets those pixels)
                r = min(w, h) / 2.0
                cut_r = r * 0.9
                off = r * 0.42
                outer = (cx - r, cy - r, cx + r, cy + r)
                cut = (cx + off - cut_r, cy - cut_r, cx + off + cut_r, cy + cut_r)
                if filled:
                    d.ellipse(outer, fill=solid)
                else:
                    d.ellipse(outer, outline=solid, width=width)
                d.ellipse(cut, fill=(0, 0, 0, 0))
                if not filled:
                    d.ellipse(cut, outline=solid, width=width)
            elif kind == "Speech Bubble":
                bh = h * 0.78
                tail_top = top + bh
                bubble = (left, top, right, top + bh)
                radius = max(4, min(w, bh) * 0.22)
                tail = [(left + w * 0.22, tail_top - 1),
                        (left + w * 0.30, bottom - 1),
                        (left + w * 0.40, tail_top - 1)]
                try:
                    if filled:
                        d.rounded_rectangle(bubble, radius=radius, fill=solid)
                    else:
                        d.rounded_rectangle(bubble, radius=radius,
                                            outline=solid, width=width)
                except Exception:
                    (d.rectangle(bubble, fill=solid) if filled
                     else d.rectangle(bubble, outline=solid, width=width))
                if filled:
                    d.polygon(tail, fill=solid)
                else:
                    try:
                        d.polygon(tail, outline=solid, width=width)
                    except TypeError:
                        d.polygon(tail, outline=solid)
            elif kind == "Star":
                outer = max(abs(ex - sx), abs(ey - sy)) / 2
                poly(star_polygon(cx, cy, outer, outer * 0.45, 5))
            elif kind == "Heart":
                poly(heart_polygon(cx, cy, max(abs(ex - sx), abs(ey - sy))))
        if alpha < 255:
            overlay.putalpha(overlay.getchannel("A").point(
                lambda p, k=alpha: p * k // 255))
        layer = self.active_image()
        if self.layers[self.active_layer].get("alpha_lock", False):
            la = layer.crop((x0, y0, x1, y1)).getchannel("A")
            overlay.putalpha(ImageChops.multiply(overlay.getchannel("A"), la))
        if self.selection_mask is not None:
            sm = self.selection_mask.crop((x0, y0, x1, y1))
            overlay.putalpha(ImageChops.multiply(overlay.getchannel("A"), sm))
        if overlay.getchannel("A").getextrema()[1] == 0:
            # every pixel got masked away (shape outside the selection,
            # alpha lock over empty pixels, opacity 0) — tell the user why
            # they "don't see the shape" instead of committing silence.
            # Stored as a hint: stop_paint flushes it AFTER update_status(),
            # which would otherwise overwrite the message immediately.
            self._shape_commit_hint = (
                "Nothing drawn — the shape fell outside the selection/"
                "locked pixels (or opacity is 0).")
        layer.alpha_composite(overlay, (x0, y0))
        return (x0, y0, x1, y1)
    def draw_shape_preview(self, x, y, constrained=False):
        if self.preview_id:
            self.canvas.delete(self.preview_id)
            self.preview_id = None
        self.canvas.delete("shape_preview_extra")
        ex, ey = x, y
        if constrained:
            dx = x - self.start_x
            dy = y - self.start_y
            m = max(abs(dx), abs(dy))
            ex = self.start_x + (1 if dx >= 0 else -1) * m
            ey = self.start_y + (1 if dy >= 0 else -1) * m
        sx, sy = self.start_x, self.start_y
        width = max(1, int(self.brush_size * self.zoom))
        color = self.secondary_color if self.stroke_button == 3 else self.current_color
        z = self.zoom
        if self.current_tool == "Line":
            self.preview_id = self.canvas.create_line(sx * z, sy * z, ex * z, ey * z,
                                                      fill=color, width=width)
        elif self.current_tool == "Rectangle" or self.current_tool == "Rounded Rectangle":
            self.preview_id = self.canvas.create_rectangle(sx * z, sy * z,
                                                           ex * z, ey * z,
                                                           outline=color, width=width)
        elif self.current_tool == "Ellipse":
            self.preview_id = self.canvas.create_oval(sx * z, sy * z,
                                                      ex * z, ey * z,
                                                      outline=color, width=width)
        elif self.current_tool == "Triangle":
            left, top = sx * z, min(sy, ey) * z
            right, bottom = ex * z, max(sy, ey) * z
            self.preview_id = self.canvas.create_polygon(
                (sx + ex) / 2 * z, top, right, bottom, left, bottom,
                outline=color, width=width, fill="")
        elif self.current_tool == "Diamond":
            cx, cy = (sx + ex) / 2 * z, (sy + ey) / 2 * z
            rx, ry = abs(ex - sx) / 2 * z, abs(ey - sy) / 2 * z
            self.preview_id = self.canvas.create_polygon(
                cx, cy - ry, cx + rx, cy, cx, cy + ry, cx - rx, cy,
                outline=color, width=width, fill="")
        elif self.current_tool == "Hexagon":
            cx, cy = (sx + ex) / 2 * z, (sy + ey) / 2 * z
            pts = [v * z for p in regular_polygon((sx + ex) / 2, (sy + ey) / 2,
                                                  max(abs(ex - sx), abs(ey - sy)) / 2, 6)
                   for v in p]
            self.preview_id = self.canvas.create_polygon(*pts, outline=color,
                                                         width=width, fill="")
        elif self.current_tool == "Pentagon":
            pts = [v * z for p in regular_polygon((sx + ex) / 2, (sy + ey) / 2,
                                                  max(abs(ex - sx), abs(ey - sy)) / 2, 5)
                   for v in p]
            self.preview_id = self.canvas.create_polygon(*pts, outline=color,
                                                         width=width, fill="")
        elif self.current_tool == "Moon":
            # two ovals: the second (extra) one is wiped with the preview
            cx, cy = (sx + ex) / 2 * z, (sy + ey) / 2 * z
            r = min(abs(ex - sx), abs(ey - sy)) / 2 * z
            cut_r, off = r * 0.9, r * 0.42
            self.preview_id = self.canvas.create_oval(cx - r, cy - r,
                                                      cx + r, cy + r,
                                                      outline=color, width=width)
            self.canvas.create_oval(cx + off - cut_r, cy - cut_r,
                                    cx + off + cut_r, cy + cut_r,
                                    outline=color, width=width,
                                    tags=("shape_preview_extra",))
        elif self.current_tool == "Speech Bubble":
            top = min(sy, ey) * z
            bottom = max(sy, ey) * z
            left = sx * z
            right = ex * z
            bh = top + (bottom - top) * 0.78
            self.preview_id = self.canvas.create_rectangle(
                left, top, right, bh, outline=color, width=width)
            self.canvas.create_line(left + (right - left) * 0.22, bh - 1,
                                    left + (right - left) * 0.30, bottom,
                                    left + (right - left) * 0.40, bh - 1,
                                    fill=color, width=width,
                                    tags=("shape_preview_extra",))
        elif self.current_tool == "Cross":
            cx, cy = (sx + ex) / 2 * z, (sy + ey) / 2 * z
            half = min(abs(ex - sx), abs(ey - sy)) / 2 * z
            thick = max(4, min(abs(ex - sx), abs(ey - sy)) * 0.34) * z / 2
            self.preview_id = self.canvas.create_polygon(
                cx - thick, cy - half, cx + thick, cy - half,
                cx + thick, cy - thick, cx + half, cy - thick,
                cx + half, cy + thick, cx + thick, cy + thick,
                cx + thick, cy + half, cx - thick, cy + half,
                cx - thick, cy + thick, cx - half, cy + thick,
                cx - half, cy - thick, cx - thick, cy - thick,
                outline=color, width=width, fill="")
        elif self.current_tool == "Star":
            cx = (sx + ex) / 2
            cy = (sy + ey) / 2
            outer = max(abs(ex - sx), abs(ey - sy)) / 2
            pts = [v * z for p in star_polygon(cx, cy, outer, outer * 0.45, 5)
                   for v in p]
            self.preview_id = self.canvas.create_polygon(*pts, outline=color,
                                                         width=width, fill="")
        elif self.current_tool == "Heart":
            cx = (sx + ex) / 2
            cy = (sy + ey) / 2
            size = max(abs(ex - sx), abs(ey - sy))
            pts = [v * z for p in heart_polygon(cx, cy, size) for v in p]
            self.preview_id = self.canvas.create_polygon(*pts, outline=color,
                                                         width=width, fill="")
        elif self.current_tool == "Arrow":
            self.preview_id = self.canvas.create_line(sx * z, sy * z, ex * z, ey * z,
                                                      fill=color, width=width)
        self.raise_overlays()
    def apply_gradient(self, x0, y0, x1, y1):
        self.save_history("Gradient")
        try:
            gtype = self.gradient_type_var.get()
            if gtype == "Radial":
                grad = ImageDraw.radial_gradient("L")
            elif gtype in ("Conical", "Diamond"):
                grad = make_gradient_l(gtype)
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
            layer = self.detach_active()
            mask = self.selection_mask if self.selection_mask is not None else None
            if self.layers[self.active_layer].get("alpha_lock", False):
                al = layer.getchannel("A")
                colored.putalpha(ImageChops.multiply(colored.getchannel("A"), al))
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
        for _ in range(96):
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
        if self.selection_mask is None and kind not in ("Opaque",):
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
        elif kind == "Border":
            thick = simpledialog.askinteger("Border Selection", "Thickness (px):",
                                            initialvalue=2, minvalue=1, maxvalue=50)
            if thick is None:
                return
            eroded = mask.filter(ImageFilter.MinFilter(thick * 2 + 1))
            mask = ImageChops.subtract(mask, eroded)
        elif kind == "Opaque":
            mask = self.active_image().getchannel("A").point(lambda p: 255 if p > 0 else 0)
        else:
            return
        self.set_selection_mask(mask, self.selection_shape or "Rectangle Select",
                                None, feather=False)
    def stroke_selection(self):
        if self.selection_mask is None:
            messagebox.showinfo("Selection", "Create a selection first.")
            return
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
            return
        self.save_history("Stroke Selection")
        border = ImageChops.subtract(self.selection_mask,
                                     self.selection_mask.filter(ImageFilter.MinFilter(5)))
        if border.getbbox() is None:
            border = self.selection_mask
        r, g, b, a = self.get_draw_color()
        stamp = Image.new("RGBA", (self.workspace_width, self.workspace_height), (r, g, b, 0))
        stamp.putalpha(border.point(lambda p, al=a: p * al // 255))
        layer = self.detach_active()
        if self.layers[self.active_layer].get("alpha_lock", False):
            stamp.putalpha(ImageChops.multiply(stamp.getchannel("A"), layer.getchannel("A")))
        layer.alpha_composite(stamp)
        box = border.getbbox()
        if box:
            self.queue_display_update(box)
        self.flush_display_now()
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()
    def paste_clipped(self, target, source, dest):
        x, y = int(dest[0]), int(dest[1])
        w, h = target.size
        sx, sy = max(0, -x), max(0, -y)
        dx, dy = max(0, x), max(0, y)
        cw = min(source.width - sx, w - dx)
        ch = min(source.height - sy, h - dy)
        if cw <= 0 or ch <= 0:
            return
        target.paste(source.crop((sx, sy, sx + cw, sy + ch)), (dx, dy))
    def transform_selection_content(self, kind):
        if self.selection_mask is None or self.selection_box is None:
            messagebox.showinfo("Selection", "Create a selection first.")
            return
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
            return
        box = self.selection_box
        img = self.detach_active()
        m = self.selection_mask
        crop = img.crop(box)
        omcrop = m.crop(box)
        if kind == "Rotate 90 CW":
            op = TRANS.ROTATE_270
        elif kind == "Rotate 90 CCW":
            op = TRANS.ROTATE_90
        elif kind == "Flip Horizontal":
            op = TRANS.FLIP_LEFT_RIGHT
        else:
            op = TRANS.FLIP_TOP_BOTTOM
        crop = crop.transpose(op)
        mcrop = omcrop.transpose(op)
        nw, nh = crop.size
        cx = (box[0] + box[2]) // 2
        cy = (box[1] + box[3]) // 2
        nx0 = cx - nw // 2
        ny0 = cy - nh // 2
        self.save_history(f"{kind} Selection")
        inv = ImageChops.subtract(Image.new("L", omcrop.size, 255), omcrop)
        old = img.crop(box)
        old.putalpha(ImageChops.multiply(old.getchannel("A"), inv))
        img.paste(old, box)
        # composite (not paste): pasting the rotated crop used to wipe
        # the transparent corners of its bounding box over other content
        self.composite_at(img, crop, (nx0, ny0))
        newmask = Image.new("L", (self.workspace_width, self.workspace_height), 0)
        self.paste_clipped(newmask, mcrop, (nx0, ny0))
        self.selection_mask = newmask
        self.selection_box = newmask.getbbox()
        oldbox = box
        if self.selection_box is None:
            self.clear_selection()
            newbox = oldbox
        else:
            newbox = self.selection_box
            self.redraw_selection_overlay()
        self.queue_display_update(union_boxes(oldbox, newbox))
        self.flush_display_now()
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()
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
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
            return
        self.copy_selection()
        if not self.clipboard:
            return
        self.save_history("Cut")
        box = self.clipboard["box"]
        layer = self.detach_active()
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
        if not self.paste_new_layer_var.get() and self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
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
            layer = self.detach_active()
            dirty = self.composite_at(layer, source, dest)
            if dirty:
                self.update_display_region(dirty)
            self.update_layer_thumbnail()
            self.update_layer_highlight()
        self.update_status()
    def delete_selection(self):
        if self.selection_mask is None:
            self.clear_active_layer()
            return
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
            return
        self.save_history("Clear Selection")
        box = self.selection_box
        mask = self.selection_mask.crop(box)
        inverse = ImageChops.subtract(Image.new("L", mask.size, 255), mask)
        layer = self.detach_active()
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
        if self._pointer_poll is not None:
            try:
                self.root.after_cancel(self._pointer_poll)
            except tk.TclError:
                pass
            self._pointer_poll = None
        self._cr_tail = None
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
        self.canvas.delete("shape_preview_extra")
        return aborted
    def cancel_shape(self, event=None):
        if self.text_editing:
            self.cancel_text_edit()
            return "break"
        if self._mc_snapshot is not None:
            self._mc_cancel()
            return "break"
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
                 # Snapshots alias the live buffers (LazyLayerImage) so
                 # undo history costs no memory until an edit detaches.
                 "image": l["image"] if light else LazyLayerImage(l["image"]),
                 "visible": l["visible"],
                 "opacity": l.get("opacity", 255),
                 "mode": l.get("mode", "Normal"),
                 "locked": l.get("locked", False),
                 "alpha_lock": l.get("alpha_lock", False)}
                for l in self.layers
            ],
            "active": self.active_layer,
            "width": self.workspace_width,
            "height": self.workspace_height,
        }
    def push_state(self, state, description):
        self._dirty = True
        self.undo_stack.append(state)
        self.history_labels.append(description)
        while len(self.undo_stack) > self.max_history:
            self.undo_stack.pop(0)
            if self.history_labels:
                self.history_labels.pop(0)
        self.redo_stack.clear()
        self.redo_labels.clear()
        self.refresh_history()
        self._history_rev += 1  # invalidate lazy MB counter
    def _measure_history_bytes(self):
        """Unique buffers actually held by undo/redo snapshots.
        With lazy copy-on-write most snapshots alias live layer buffers,
        so the real footprint is far below layers x states.
        """
        seen = set()
        total = 0
        for state in self.undo_stack + self.redo_stack:
            for l in state["layers"]:
                image = l["image"]
                raw = image.unwrap() if isinstance(image, LazyLayerImage) else image
                key = id(raw)
                if key in seen:
                    continue
                seen.add(key)
                total += raw.width * raw.height * 4
        return total
    def save_history(self, description="Action", detach=True):
        if self.text_editing and not self._committing_text:
            self.commit_text()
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
        # ids of old buffers may be reused after GC — a cached thumbnail
        # keyed by id() could show stale pixels after undo/redo
        self.thumb_cache.clear()
        self.layers = [
            {"name": l["name"], "image": (l["image"].unwrap()
             if isinstance(l["image"], LazyLayerImage) else l["image"]).copy(),
             "visible": l["visible"], "opacity": l.get("opacity", 255),
             "mode": l.get("mode", "Normal"),
             "locked": l.get("locked", False),
             "alpha_lock": l.get("alpha_lock", False)}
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
        if self.text_editing:
            self.commit_text()
        self.abort_stroke()
        self._mc_cancel()
        self.cancel_pending_display()
        if not self.undo_stack:
            return
        self.redo_stack.append(self.capture_state(light=False))
        self.redo_labels.append(self.history_labels.pop() if self.history_labels else "Action")
        self.restore_state(self.undo_stack.pop())
        self.refresh_history()
    def redo(self):
        if self.text_editing:
            self.commit_text()
        self.abort_stroke()
        self._mc_cancel()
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
    def history_seek(self, event):
        if self.text_editing:
            self.commit_text()
        rows = len(self.history_labels)
        if rows == 0:
            return
        try:
            idx = self.history_list.nearest(event.y)
        except tk.TclError:
            return
        if not (0 <= idx < rows):
            return
        self.abort_stroke()
        self._mc_cancel()
        self.cancel_pending_display()
        # history_labels[0] is the pristine document ("New Image") and has
        # no undo_stack entry — row k maps to undo_stack[k-1]. The old
        # code was off by one and restored the wrong state.
        if idx == 0:
            if self.initial_state is None:
                return
            self.undo_stack = []
            self.history_labels = ["New Image"]
        else:
            if idx - 1 >= len(self.undo_stack):
                return
            self.undo_stack = self.undo_stack[:idx]
            self.history_labels = self.history_labels[:idx + 1]
        self.redo_stack.clear()
        self.redo_labels.clear()
        if self.undo_stack:
            self.restore_state(self.undo_stack[-1])
        else:
            self.restore_state(self.initial_state)
        self.refresh_history()
    def make_thumbnail(self, image):
        key = (id(image), image.size)
        hit = self.thumb_cache.get(key)
        if hit is not None:
            return hit[1]
        thumb = image.copy()
        thumb.thumbnail((28, 28), RESAMPLE_BOX)
        checker = self._thumb_checker()
        checker.paste(thumb, ((32 - thumb.width) // 2, (32 - thumb.height) // 2), thumb)
        photo = ImageTk.PhotoImage(checker)
        # keep every photo handed to a Tk widget referenced forever —
        # clearing the cache could GC an image a layer row still displays
        self.layer_thumbnails.append(photo)
        if len(self.thumb_cache) > 80:
            self.thumb_cache.clear()
        self.thumb_cache[key] = (image, photo)
        return photo
    _THUMB_CHECKER = None
    def _thumb_checker(self):
        cls = type(self)
        if cls._THUMB_CHECKER is None:
            base = Image.new("RGBA", (32, 32), (255, 255, 255, 255))
            d = ImageDraw.Draw(base)
            for ty in range(0, 32, 8):
                for tx in range(0, 32, 8):
                    if (tx // 8 + ty // 8) % 2 == 0:
                        d.rectangle((tx, ty, tx + 7, ty + 7), fill=(220, 220, 220, 255))
            cls._THUMB_CHECKER = base
        return cls._THUMB_CHECKER.copy()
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
            def toggle_alpha(event, idx=index):
                self.root.after_idle(lambda: self.toggle_alpha_lock(idx))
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
            vis = tk.Label(frame, image=self._vis_icons["on" if layer["visible"] else "off"],
                           bg=background)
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
            al = tk.Label(frame, text="A", bg=background, fg=foreground,
                          font=("Segoe UI", 9, "bold"), cursor="hand2")
            al.pack(side="right", padx=(0, 5))
            al.bind("<Button-1>", toggle_alpha)
            self.layer_rows[index] = (frame, vis, thumb, name, al)
            if hasattr(self, "right_scroll"):
                self.right_scroll.bind_widget(frame)
        self.sync_layer_opacity_ui()
    def layer_display_name(self, layer):
        op = int(layer.get("opacity", 255))
        mode = layer.get("mode", "Normal")
        text = ("[L] " if layer.get("locked", False) else "") + layer["name"]
        if layer.get("alpha_lock", False):
            text += " [A]"
        if mode != "Normal":
            text += f" [{mode}]"
        if op < 255:
            text += f" ({round(op * 100 / 255)}%)"
        return text
    def update_layer_highlight(self):
        for idx, row in self.layer_rows.items():
            if not (0 <= idx < len(self.layers)):
                continue
            frame, vis, thumb, name, al = row
            is_active = idx == self.active_layer
            bg = ACCENT if is_active else PANEL
            fg = "#ffffff" if is_active else TEXT
            frame.configure(bg=bg)
            for widget in (vis, thumb, name, al):
                widget.configure(bg=bg, fg=fg)
            vis.configure(image=self._vis_icons["on" if self.layers[idx]["visible"] else "off"])
            al.configure(fg=ACCENT if self.layers[idx].get("alpha_lock", False) else TEXT)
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
    def toggle_alpha_lock(self, index=None):
        if index is None:
            index = self.active_layer
        if not (0 <= index < len(self.layers)):
            return
        self.layers[index]["alpha_lock"] = not self.layers[index].get("alpha_lock", False)
        self.update_layer_highlight()
        self.update_status()
    def flip_active_layer(self, direction):
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
            return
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
    def toggle_layer_lock(self, index=None):
        if index is None:
            index = self.active_layer
        if not (0 <= index < len(self.layers)):
            return
        self.layers[index]["locked"] = not self.layers[index].get("locked", False)
        self.update_layer_highlight()
        self.update_status()
        self.update_layer_thumbnail(index)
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
        self.layers[-1]["locked"] = source.get("locked", False)
        self.layers[-1]["alpha_lock"] = source.get("alpha_lock", False)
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
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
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
    def show_histogram(self):
        if self.hist_window is not None and self.hist_window.winfo_exists():
            self.hist_window.destroy()
        self.hist_window = tk.Toplevel(self.root)
        self.hist_window.title("Histogram")
        self.hist_window.configure(bg=PANEL)
        self.hist_window.geometry("360x260")
        self.hist_window.resizable(False, False)
        cv = tk.Canvas(self.hist_window, width=320, height=170, bg=HEADER,
                       highlightthickness=0)
        cv.pack(padx=12, pady=(12, 4))
        merged = self.composite_image().convert("L")
        hist = merged.histogram()
        maxv = max(hist) or 1
        for i, v in enumerate(hist):
            h = max(1, int(v / maxv * 150))
            cv.create_rectangle(i * 1.2 + 8, 160 - h, i * 1.2 + 10.2, 160,
                                fill=ACCENT, outline="")
        cv.create_line(8, 160, 312, 160, fill="#8f8fa3")
        info = (f"Mean: {sum(v * i for i, v in enumerate(hist)) // (sum(hist) or 1)}   "
                f"Minimum: {next((i for i, v in enumerate(hist) if v), 0)}   "
                f"Maximum: {max(i for i, v in enumerate(hist) if v)}")
        tk.Label(self.hist_window, text=info, bg=PANEL, fg=TEXT,
                 font=("Consolas", 9)).pack(pady=(0, 4))
        ttk.Button(self.hist_window, text="Refresh", command=self.show_histogram).pack(pady=(0, 10))
    def apply_channel_mixer(self):
        dlg = tk.Toplevel(self.root)
        dlg.title("Channel Mixer")
        dlg.configure(bg=PANEL)
        dlg.transient(self.root)
        dlg.resizable(False, False)
        dlg.grab_set()
        weights = [[100, 0, 0], [0, 100, 0], [0, 0, 100]]
        vars9 = []
        for row in range(3):
            tk.Label(dlg, text=["Red out", "Green out", "Blue out"][row],
                     bg=PANEL, fg="#ffffff", font=("Segoe UI", 9, "bold")).grid(
                row=row, column=0, padx=8, pady=4, sticky="w")
            for col in range(3):
                v = tk.IntVar(value=weights[row][col])
                tk.Scale(dlg, from_=-100, to=200, orient="horizontal", variable=v,
                         bg=PANEL, fg=TEXT, troughcolor=HEADER,
                         highlightthickness=0, length=90, showvalue=False).grid(
                    row=row, column=col + 1, padx=4, pady=4)
                tk.Label(dlg, textvariable=v, bg=PANEL, fg=TEXT_DIM,
                         width=4).grid(row=row, column=col + 4, padx=(0, 6))
                vars9.append(v)
        tk.Label(dlg, text="  R      G      B", bg=PANEL, fg=TEXT_DIM,
                 font=("Consolas", 8)).grid(row=3, column=1, columnspan=4, sticky="w")
        def reset():
            for v, val in zip(vars9, [100, 0, 0, 0, 100, 0, 0, 0, 100]):
                v.set(val)
        btns = tk.Frame(dlg, bg=PANEL)
        btns.grid(row=4, column=0, columnspan=5, pady=10)
        ttk.Button(btns, text="Reset", command=reset).pack(side="left", padx=5)
        def apply():
            if self.active_layer_locked():
                messagebox.showwarning("Layer locked",
                                       "Unlock the layer to apply an effect.", parent=dlg)
                return
            w = [[vars9[r * 3 + c].get() for c in range(3)] for r in range(3)]
            image = self.active_image().convert("RGBA")
            rgb = image.convert("RGB")
            a = image.getchannel("A")
            chans = rgb.split()
            outs = []
            for row in w:
                acc = None
                for i, wgt in enumerate(row):
                    if not wgt:
                        continue
                    scaled = chans[i].point(lambda p, k=wgt: max(0, min(255, p * k // 100)))
                    acc = scaled if acc is None else ImageChops.add(acc, scaled)
                if acc is None:
                    acc = Image.new("L", image.size, 0)
                outs.append(acc)
            new = Image.merge("RGB", outs).convert("RGBA")
            new.putalpha(a)
            self.save_history("Channel Mixer")
            self.layers[self.active_layer]["image"] = new
            self.composite_cache.clear()
            self.rebuild_display()
            self.update_layer_thumbnail()
            self.update_layer_highlight()
            self.update_status()
            dlg.destroy()
        ttk.Button(btns, text="OK", command=apply).pack(side="left", padx=5)
        dlg.bind("<Escape>", lambda e: dlg.destroy())
    def apply_effect(self, effect):
        # busy cursor while a heavy filter runs, restored no matter what
        try:
            self.root.configure(cursor="watch")
            self.root.update_idletasks()
            self._apply_effect_inner(effect)
        finally:
            self.root.configure(cursor="")
    def _apply_effect_inner(self, effect):
        if self.text_editing:
            self.commit_text()
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
            return
        if effect == "Channel Mixer":
            self.apply_channel_mixer()
            return
        image = self.active_image().convert("RGBA")
        rgb = image.convert("RGB")
        a = image.getchannel("A")
        new_image = None
        # effects honor the active selection: the filtered result is
        # composited back only inside the selection mask, so the rest
        # of the layer stays untouched (Photoshop-style local filters)
        sel_mask = self.selection_mask if self.selection_mask is not None else None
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
        elif effect == "Vibrance":
            new_image = with_alpha(ImageEnhance.Color(rgb).enhance(1.35))
        elif effect == "Gradient Map":
            new_image = with_alpha(
                ImageOps.colorize(ImageOps.grayscale(rgb), self.secondary_color,
                                  self.current_color))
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
        elif effect == "Replace Color":
            target_hex = simpledialog.askstring(
                "Replace Color", "Color to replace (hex):",
                initialvalue=self.secondary_color)
            if not target_hex:
                return
            replacement = simpledialog.askstring(
                "Replace Color", "Replacement color (hex):",
                initialvalue=self.current_color)
            if not replacement:
                return
            tol = simpledialog.askinteger(
                "Replace Color", "Tolerance (0-255):",
                initialvalue=max(0, int(self.tolerance_var.get())),
                minvalue=0, maxvalue=255)
            if tol is None:
                return
            try:
                target = ImageColor.getcolor(target_hex.strip(), "RGB")
                repl = ImageColor.getcolor(replacement.strip(), "RGB")
            except Exception:
                messagebox.showerror("Replace Color", "Invalid color hex.")
                return
            diff = ImageChops.difference(rgb, Image.new("RGB", rgb.size, target))
            dist = ImageChops.lighter(ImageChops.lighter(
                diff.getchannel("R"), diff.getchannel("G")), diff.getchannel("B"))
            near = dist.point(lambda p, t=tol: 255 if p <= t else 0)
            repl_img = Image.new("RGB", rgb.size, repl)
            new_image = with_alpha(Image.composite(repl_img, rgb, near))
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
            # at most ~8 offset samples: blending the full image once per
            # pixel of radius made large radii take seconds
            step = max(1, radius // 8)
            acc_img = image.copy()
            count = 1
            for d in range(step, radius + 1, step):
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
            # ImageFilter.Emboss does not exist (the constant is EMBOSS);
            # this crashed with AttributeError in 1.0
            new_image = image.filter(ImageFilter.EMBOSS)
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
        elif effect == "Pencil Sketch":
            gray = ImageOps.grayscale(rgb)
            sketch = ImageChops.screen(gray, ImageOps.invert(gray).filter(
                ImageFilter.GaussianBlur(4)))
            new_image = with_alpha(Image.merge("RGB", (sketch, sketch, sketch)))
        elif effect == "Old Photo":
            sep = ImageOps.colorize(ImageOps.grayscale(rgb), "#3a2417", "#e6cfa8")
            grad = Image.radial_gradient("L").resize(image.size, RESAMPLE_BILINEAR)
            vig = grad.point(lambda p: int(255 - p * 80 // 100))
            out = ImageChops.multiply(sep, Image.merge("RGB", (vig, vig, vig)))
            nw, nh = max(1, image.width // 4), max(1, image.height // 4)
            small = Image.frombytes("L", (nw, nh), os.urandom(nw * nh)).resize(
                image.size, RESAMPLE_NEAR)
            noise = small.point(lambda p: int((p - 128) * 6 / 100))
            pos = Image.merge("RGB", (noise.point(lambda p: max(0, p)),) * 3)
            neg = Image.merge("RGB", (noise.point(lambda p: max(0, -p)),) * 3)
            out = ImageChops.subtract(ImageChops.add(out, pos), neg)
            new_image = with_alpha(out)
        elif effect == "Tilt Shift":
            radius = max(2, min(30, int(self.blur_radius_var.get()) * 2))
            blurred = image.filter(ImageFilter.GaussianBlur(radius))
            grad = Image.radial_gradient("L").resize(image.size, RESAMPLE_BILINEAR)
            new_image = Image.composite(image, blurred, grad)
        elif effect == "Neon Glow":
            edges = ImageOps.grayscale(rgb).filter(ImageFilter.FIND_EDGES)
            edges = ImageOps.invert(edges)
            glow = ImageOps.colorize(edges, black=self.secondary_color,
                                     white=self.current_color)
            new_image = with_alpha(glow)
        elif effect == "Dream Glow":
            blurred = image.filter(ImageFilter.GaussianBlur(6)).convert("RGB")
            new_image = with_alpha(ImageChops.screen(rgb, blurred))
        elif effect == "Oil Paint":
            # posterize + smooth = painterly blobs
            small = rgb.filter(ImageFilter.MedianFilter(7))
            quant = small.point(lambda p: (p // 32) * 32)
            edges = rgb.filter(ImageFilter.FIND_EDGES).convert("L")
            edges = edges.point(lambda p: 255 if p > 90 else 0)
            painterly = Image.composite(
                Image.new("RGB", rgb.size, (255, 255, 255)), quant, edges)
            painterly = painterly.filter(ImageFilter.SMOOTH)
            new_image = with_alpha(painterly)
        elif effect == "Cartoon":
            # flat color areas + dark ink outlines
            flat = rgb.point(lambda p: (p // 48) * 48 + 24)
            gray = ImageOps.grayscale(rgb)
            edges = gray.filter(ImageFilter.FIND_EDGES).filter(
                ImageFilter.GaussianBlur(1)).point(lambda p: 0 if p > 30 else 255)
            ink = ImageOps.invert(edges).point(lambda p: 255 if p > 200 else 0)
            cartoon = Image.composite(
                Image.new("RGB", rgb.size, (0, 0, 0)), flat, ink)
            new_image = with_alpha(cartoon)
        elif effect == "Scanlines":
            # CRT-style horizontal scanlines: even rows dimmed to ~55% —
            # a 1x2 pattern stretched with NEAREST instead of the old
            # per-pixel Python loop (O(w*h/2) interpreted steps)
            pattern = Image.new("L", (1, 2))
            pattern.putpixel((0, 0), 255)
            pattern.putpixel((0, 1), 140)
            mask = pattern.resize(rgb.size, RESAMPLE_NEAR)
            new_image = with_alpha(ImageChops.multiply(rgb, mask.convert("RGB")))
        elif effect == "Thermal":
            # false-color heatmap: black->purple->red->yellow->white bands
            gray = ImageOps.grayscale(rgb)
            bands = []
            for p in range(256):
                if p < 51:
                    bands.append((0, 0, int(p * 5)))
                elif p < 102:
                    bands.append((int((p - 51) * 5), 0, int(255 - (p - 51) * 5)))
                elif p < 153:
                    bands.append((255, int((p - 102) * 5), 0))
                elif p < 204:
                    bands.append((255, 255, int((p - 153) * 5)))
                else:
                    v = int((p - 204) * 5)
                    bands.append((255, min(255, 255 + v - 128), min(255, v)))
            lut_r = [c[0] for c in bands]
            lut_g = [c[1] for c in bands]
            lut_b = [c[2] for c in bands]
            r, g, b = (gray.copy() for _ in range(3))
            new_image = with_alpha(Image.merge(
                "RGB", (r.point(lut_r), g.point(lut_g), b.point(lut_b))))
        elif effect == "Chrome":
            # metallic look: grayscale ramp bent by a sine curve
            gray = ImageOps.grayscale(rgb)
            lut = [int(127.5 + 127.5 * math.sin(i / 255.0 * math.pi * 2))
                   for i in range(256)]
            chrome = gray.point(lut)
            new_image = with_alpha(Image.merge("RGB", (chrome, chrome, chrome)))
        elif effect == "Kaleidoscope":
            # mirrored halves top/bottom + left/right with a hue twist
            w, h = rgb.size
            half_v = rgb.crop((0, 0, w // 2, h)).transpose(TRANS.FLIP_LEFT_RIGHT)
            top = Image.new("RGB", (w, h))
            top.paste(rgb, (0, 0))
            top.paste(half_v, (w // 2, 0))
            half_h = top.crop((0, 0, w, h // 2)).transpose(TRANS.FLIP_TOP_BOTTOM)
            out = top.copy()
            out.paste(half_h, (0, h // 2))
            hsv = out.convert("HSV")
            hh, ss, vv = hsv.split()
            hh = hh.point(lambda p: (p + 40) % 256)
            out = Image.merge("HSV", (hh, ss, vv)).convert("RGB")
            new_image = with_alpha(out)
        if new_image is None:
            return
        if sel_mask is not None:
            # composite the filtered image back through the selection
            # mask: unselected pixels keep their original values; the
            # mask is resized to the layer in case of any size mismatch
            if sel_mask.size != image.size:
                sel_mask = sel_mask.resize(image.size, RESAMPLE_NEAR)
            new_image = Image.composite(new_image, image, sel_mask)
        self.save_history(f"Effect: {effect}")
        self.layers[self.active_layer]["image"] = new_image
        self.composite_cache.clear()
        self.rebuild_display()
        self.update_layer_thumbnail()
        self.update_layer_highlight()
        self.update_status()
    def clear_all_layers(self):
        if not self.confirm_discard():
            return
        if self.text_editing:
            self.commit_text()
        self._mc_cancel()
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
        if not self.confirm_discard():
            return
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
        if self.text_editing:
            self.commit_text()
        self._mc_cancel()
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
        locked = "[L]" if self.active_layer_locked() else ""
        al = " [A]" if self.layers[self.active_layer].get("alpha_lock", False) else ""
        info = (
            f"Canvas: {self.workspace_width} x {self.workspace_height} ({mp:.2f} MP)\n"
            f"Display: {self.display_size[0]} x {self.display_size[1]} ({display_mp:.2f} MP)\n"
            f"Zoom: {self.zoom_var.get()}  |  Cap: {self.zoom_cap():.2f}x\n"
            f"Layers: {len(self.layers)}  |  Active: {locked}{al} "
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
    def show_shortcuts(self):
        win = tk.Toplevel(self.root)
        win.title("Keyboard Shortcuts")
        win.configure(bg=PANEL)
        win.transient(self.root)
        win.resizable(False, False)
        general = [
            ("Ctrl+Z / Ctrl+Y", "Undo / Redo"),
            ("Ctrl+C / X / V", "Copy / Cut / Paste"),
            ("Ctrl+Shift+C", "Copy merged (visible)"),
            ("Ctrl+Shift+V", "Paste at cursor"),
            ("Ctrl+A / Ctrl+D", "Select all / Deselect"),
            ("Delete", "Clear selection or layer"),
            ("Ctrl+O / Ctrl+S", "Open / Save"),
            ("Ctrl+N", "New image"),
            ("Ctrl+Shift+N", "New layer"),
            ("Ctrl+Shift+G", "Toggle grid"),
            ("Ctrl+0 / 1 / 2 / 4", "Fit / 100% / 200% / 400%"),
            ("Ctrl + Mouse wheel", "Zoom"),
            ("Ctrl +/− / numpad", "Zoom in / out (all key variants)"),
            ("[ / ]  and  { / }", "Brush size − / + (by 1 / 5)"),
            ("Arrow keys", "Nudge layer or selection (Shift = 10 px)"),
            ("X", "Swap primary / secondary color"),
            ("F1", "This cheat sheet"),
            ("F5", "Rebuild display"),
            ("F9", "Hide / show side panels"),
            ("F11", "Fullscreen"),
            ("Esc", "Cancel stroke / selection / text"),
        ]
        tk.Label(win, text="TOOLS", bg=PANEL, fg=ACCENT,
                 font=("Segoe UI", 9, "bold")).grid(
            row=0, column=0, padx=(16, 10), pady=(12, 4), sticky="w")
        tk.Label(win, text="GENERAL", bg=PANEL, fg=ACCENT,
                 font=("Segoe UI", 9, "bold")).grid(
            row=0, column=2, padx=(20, 10), pady=(12, 4), sticky="w")
        for i, (key, tool) in enumerate(sorted(TOOL_HOTKEYS.items())):
            r = i + 1
            tk.Label(win, text=key.upper(), bg=PANEL, fg=TEXT,
                     font=("Consolas", 9)).grid(row=r, column=0, sticky="w", padx=(16, 10))
            tk.Label(win, text=tool, bg=PANEL, fg=TEXT_DIM,
                     font=("Segoe UI", 9)).grid(row=r, column=1, sticky="w", pady=1)
        for i, (combo, desc) in enumerate(general):
            r = i + 1
            tk.Label(win, text=combo, bg=PANEL, fg=TEXT,
                     font=("Consolas", 9)).grid(row=r, column=2, sticky="w", padx=(20, 10))
            tk.Label(win, text=desc, bg=PANEL, fg=TEXT_DIM,
                     font=("Segoe UI", 9)).grid(row=r, column=3, sticky="w", pady=1)
        rows = max(len(general), len(TOOL_HOTKEYS)) + 1
        ttk.Button(win, text="Close", command=win.destroy).grid(
            row=rows, column=0, columnspan=4, pady=12)
        win.bind("<Escape>", lambda e: win.destroy())
    def show_credits(self):
        win = tk.Toplevel(self.root)
        win.title("Credits")
        win.configure(bg=PANEL)
        win.transient(self.root)
        win.resizable(False, False)
        tk.Label(win, text=f"Paintira {APP_VERSION}", bg=PANEL, fg=ACCENT,
                 font=("Segoe UI", 15, "bold")).pack(padx=48, pady=(20, 2))
        tk.Frame(win, bg=ACCENT, height=2, width=120).pack(pady=(2, 12))
        tk.Label(win, text="Author: Ździsław Dupensztyc,\n"
                           "beta testers: Axel, VortexShade.",
                 bg=PANEL, fg=TEXT, font=("Segoe UI", 10),
                 justify="center").pack(padx=48, pady=(0, 14))
        ttk.Button(win, text="Close", command=win.destroy).pack(pady=(0, 16))
        win.bind("<Escape>", lambda e: win.destroy())
    def toggle_panels(self):
        """Hide/show both side panels (F9) — a distraction-free canvas."""
        if not hasattr(self, "_panels_hidden"):
            self._panels_hidden = False
        if not self._panels_hidden:
            self._left_pack = self.left_container.pack_info()
            self._right_pack = self.right_container.pack_info()
            self.left_container.pack_forget()
            self.right_container.pack_forget()
            self._panels_hidden = True
            self.status_label.configure(text="Side panels hidden — press F9 to bring them back.")
        else:
            self.left_container.pack(**self._left_pack)
            self.right_container.pack(**self._right_pack)
            self._panels_hidden = False
            self.update_status()
    def show_about(self):
        messagebox.showinfo(
            "About Paintira",
            f"Paintira {APP_VERSION}\n\n"
            "A layer-based painting and image editing studio.\n"
            "Author: Ździsław Dupensztyc\n"
            "Beta testers: Axel, VortexShade\n\n"
            "New in 1.1: Liquify & Pinch distortion brushes, Pentagon / "
            "Moon / Speech Bubble shapes, a Credits dialog, hideable side "
            "panels (F9), a two-column tool strip and a segmented status "
            "bar — on top of everything 1.0 was missing (Sharpen & "
            "Saturation brushes, selection-aware shapes and fills, "
            "Replace Color, redrawn interface).")
    def setup_drag_and_drop(self):
        # closing the window with X asks Save / Don't save / Cancel too
        self.root.protocol("WM_DELETE_WINDOW", self.confirm_exit)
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
        if not self.confirm_discard():
            return
        path = filedialog.askopenfilename(
            title="Open Image",
            filetypes=[("Image Files", "*.png *.jpg *.jpeg *.bmp *.gif *.webp"),
                       ("All Files", "*.*")])
        if path:
            self.open_image_path(path)
    def open_image_path(self, path):
        if not self.confirm_discard():
            return
        try:
            with Image.open(path) as img:
                opened = ImageOps.exif_transpose(img).convert("RGBA")
            if self.text_editing:
                self.commit_text()
            self._mc_cancel()
            self.save_history(f"Open: {os.path.basename(path)}")
            self.workspace_width, self.workspace_height = opened.size
            self.width_var.set(str(self.workspace_width))
            self.height_var.set(str(self.workspace_height))
            self.layers = [self.make_layer("Background", opaque=True),
                           self.layer_dict(os.path.basename(path), opened, True, 255)]
            self.active_layer = 1
            self.file_path = path
            self._dirty = False
            self.push_recent_file(path)
            self.composite_cache.clear()
            self.clear_selection()
            self.refresh_layers()
            self.sync_layer_opacity_ui()
            self.rebuild_display()
            self.fit_workspace()
            self.update_status()
        except Exception as error:
            messagebox.showerror("Open Failed", f"Could not open this image.\n\n{error}")
    def open_recent(self, path):
        """Open a file from the Recent Files menu (keeps the list)."""
        if not os.path.exists(path):
            self.recent_files = [p for p in self.recent_files if p != path]
            self.create_menu()
            messagebox.showinfo("Recent Files", "That file no longer exists.")
            return
        self.open_image_path(path)
    def push_recent_file(self, path):
        """Track the file in the Recent Files menu (max 8, newest first)."""
        if path not in self.recent_files:
            self.recent_files.insert(0, path)
            del self.recent_files[8:]
        else:
            self.recent_files.remove(path)
            self.recent_files.insert(0, path)
        self.create_menu()
    def import_as_layer(self):
        """Open an image file as a NEW layer on the current canvas
        (instead of replacing the document)."""
        if self.active_layer_locked():
            self.status_label.configure(text="Layer is locked — unlock it to edit.")
            return
        path = filedialog.askopenfilename(
            title="Import as Layer",
            filetypes=[("Image Files", "*.png *.jpg *.jpeg *.bmp *.gif *.webp"),
                       ("All Files", "*.*")])
        if not path:
            return
        try:
            with Image.open(path) as img:
                opened = ImageOps.exif_transpose(img).convert("RGBA")
        except Exception as error:
            messagebox.showerror("Import Failed", f"Could not import this image.\n\n{error}")
            return
        layer_img = Image.new("RGBA", (self.workspace_width, self.workspace_height),
                              (0, 0, 0, 0))
        opened.thumbnail((self.workspace_width, self.workspace_height),
                         RESAMPLE_LANCZOS)
        layer_img.alpha_composite(opened, (
            (self.workspace_width - opened.width) // 2,
            (self.workspace_height - opened.height) // 2))
        self.save_history(f"Import Layer: {os.path.basename(path)}")
        self.layers.append(self.layer_dict(os.path.basename(path), layer_img))
        self.active_layer = len(self.layers) - 1
        self.push_recent_file(path)
        self.composite_cache.clear()
        self.refresh_layers()
        self.rebuild_display()
        self.update_status()
    def trim_to_content(self):
        """Crop the canvas to the bounding box of all visible content."""
        bbox = None
        for layer in self.layers:
            if not layer["visible"]:
                continue
            bb = layer["image"].getchannel("A").getbbox()
            if bb:
                bbox = union_boxes(bbox, bb) if bbox else bb
        if bbox is None:
            messagebox.showinfo("Trim to Content", "There is nothing to trim to.")
            return
        x0, y0, x1, y1 = bbox
        w, h = x1 - x0, y1 - y0
        if w >= self.workspace_width and h >= self.workspace_height:
            messagebox.showinfo("Trim to Content", "The canvas already fits the content.")
            return
        self.save_history("Trim to Content")
        # crop every layer by the same bounding box (full-canvas layers
        # included — the bbox came from their own content)
        self.layers = [self.layer_dict(
            l["name"], l["image"].crop((x0, y0, x1, y1)),
            l["visible"], l.get("opacity", 255), l.get("mode", "Normal"))
            for l in self.layers]
        self.workspace_width, self.workspace_height = w, h
        self.width_var.set(str(w))
        self.height_var.set(str(h))
        self.composite_cache.clear()
        self.clear_selection()
        self.refresh_layers()
        # fit may land on the same zoom value and skip the rebuild via
        # set_zoom's early return — render once explicitly first
        self.rebuild_display()
        self.fit_workspace()
        self.update_status()
    def quick_save(self):
        if self.text_editing:
            self.commit_text()
        if self.file_path:
            self.save_image_to_path(self.file_path)
        else:
            self.save_image()
    def confirm_discard(self):
        """Guard before replacing the document (open / new / drop).
        Returns True when it is safe to continue (changes saved or
        user chose to discard). Shows the same English prompt as the
        exit dialog: Save / Don't save / Cancel.
        """
        if self.text_editing:
            self.commit_text()
        if not self._dirty:
            return True
        answer = messagebox.askyesnocancel(
            "Unsaved Changes",
            f"Your changes to \"{os.path.basename(self.file_path) if self.file_path else 'Untitled'}\" "
            "will be lost.\n\nSave before continuing?")
        if answer is None:  # Cancel
            return False
        if answer:  # Save
            if self.file_path:
                self.save_image_to_path(self.file_path)
            else:
                path = filedialog.asksaveasfilename(
                    title="Save As", defaultextension=".png",
                    filetypes=[("PNG Image", "*.png"), ("JPEG Image", "*.jpg *.jpeg"),
                               ("BMP Image", "*.bmp"), ("GIF Image", "*.gif")])
                if not path:
                    return False
                self.save_image_to_path(path)
            if self._dirty:  # save failed -> keep the document open
                return False
        return True
    def confirm_exit(self):
        """Ask before closing: Save / Don't save / Cancel (English).
        Shown only when the document has unsaved changes; a clean
        document closes immediately.
        """
        if self.text_editing:
            self.commit_text()
        if not self._dirty:
            self.root.destroy()
            return
        dlg = tk.Toplevel(self.root)
        dlg.title("Unsaved Changes")
        dlg.configure(bg=PANEL)
        dlg.transient(self.root)
        dlg.resizable(False, False)
        dlg.grab_set()
        result = {"action": None}
        def close(action):
            result["action"] = action
            dlg.destroy()
        tk.Label(dlg, text="Save changes before closing?",
                 bg=PANEL, fg=TEXT, font=("Segoe UI", 10)).pack(padx=24, pady=(18, 6))
        name = os.path.basename(self.file_path) if self.file_path else "Untitled"
        tk.Label(dlg, text=f"Your changes to \"{name}\" will be lost if you don't save them.",
                 bg=PANEL, fg=TEXT_DIM, font=("Segoe UI", 9),
                 wraplength=280, justify="left").pack(padx=24, pady=(0, 14))
        btns = tk.Frame(dlg, bg=PANEL)
        btns.pack(pady=(0, 16))
        save_btn = self.flat_button(btns, "Save", lambda: close("save"))
        save_btn.configure(font=("Segoe UI", 9, "bold"))
        self.flat_button(btns, "Don't save", lambda: close("discard"))
        self.flat_button(btns, "Cancel", lambda: close("cancel"))
        for b in btns.winfo_children():
            b.pack_configure(side="left", padx=6)
        dlg.protocol("WM_DELETE_WINDOW", lambda: close("cancel"))
        dlg.bind("<Escape>", lambda e: close("cancel"))
        save_btn.bind("<Return>", lambda e: close("save"))
        dlg.bind("<Return>", lambda e: close("save"))
        dlg.bind("<Tab>",
                 lambda e: (e.widget.tk_focusNext().focus(), "break")[1])
        self.root.eval('')
        dlg.update_idletasks()
        # place the dialog over the main window
        rx = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_reqwidth()) // 2
        ry = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_reqheight()) // 2
        dlg.geometry(f"+{max(0, rx)}+{max(0, ry)}")
        save_btn.focus_set()
        dlg.wait_window()
        if result["action"] == "cancel" or result["action"] is None:
            return
        if result["action"] == "save":
            if self.file_path:
                self.save_image_to_path(self.file_path)
            else:
                path = filedialog.asksaveasfilename(
                    title="Save As", defaultextension=".png",
                    filetypes=[("PNG Image", "*.png"), ("JPEG Image", "*.jpg *.jpeg"),
                               ("BMP Image", "*.bmp"), ("GIF Image", "*.gif")])
                if not path:
                    return
                self.save_image_to_path(path)
            if self._dirty:  # save failed -> keep the app open
                return
        self.root.destroy()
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
        if self.text_editing:
            self.commit_text()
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
            self._dirty = False
            self.push_recent_file(path)
            self.update_status()
        except Exception as error:
            messagebox.showerror("Save Failed", f"Could not save image.\n\n{error}")
    def export_all_layers(self):
        folder = filedialog.askdirectory(title="Choose export folder")
        if not folder:
            return
        try:
            for i, layer in enumerate(self.layers):
                safe = "".join(c for c in layer["name"] if c.isalnum() or c in " _-")
                if not safe:
                    safe = f"layer_{i}"
                path = os.path.join(folder, f"{i:02d}_{safe}.png")
                layer["image"].save(path)
            messagebox.showinfo("Export", f"Exported {len(self.layers)} layers to PNG.")
        except Exception as error:
            messagebox.showerror("Export Failed", str(error))
    def update_status(self):
        if not hasattr(self, "status_label"):
            return
        name = self.layers[self.active_layer]["name"] if self.layers else "None"
        op = int(self.layers[self.active_layer].get("opacity", 255)) if self.layers else 255
        mode = self.layers[self.active_layer].get("mode", "Normal") if self.layers else "Normal"
        locked = "[L]" if self.active_layer_locked() else ""
        al = " [A]" if self.layers[self.active_layer].get("alpha_lock", False) else ""
        if self.zoom < 1.0 and self.fast_render_var.get():
            render = "BOX"
        elif self.zoom > 1.0 and self.smooth_upscale_var.get():
            render = "BILINEAR"
        else:
            render = "NEAR"
        grid_text = "Grid: ON" if self.show_grid_var.get() else "Grid: OFF"
        edit_mark = " | TEXT EDITING" if self.text_editing else ""
        selection_text = ("Selection: Active" if self.selection_mask is not None
                          else "Selection: None")
        self.status_label.configure(text=(
            f"Tool: {self.current_tool}"
            f"   |   Layer: {locked}{al}{name} [{mode}] ({round(op * 100 / 255)}%)"
            f"   |   Canvas: {self.workspace_width} x {self.workspace_height}"
            f"   |   {selection_text}"
            f"   |   {grid_text}"
            f"   |   {self.zoom_var.get()} / {render}"
            f"{edit_mark}"
        ))
        # window title: document name + dirty marker (unsaved changes)
        doc = os.path.basename(self.file_path) if self.file_path else "Untitled"
        star = "*" if self._dirty else ""
        try:
            self.root.title(f"{star}{doc} — Paintira {APP_VERSION}")
        except tk.TclError:
            pass
        self.update_perf_info()
    def typing_focus(self):
        widget = self.root.focus_get()
        return isinstance(widget, (tk.Entry, tk.Spinbox, tk.Text, ttk.Entry,
                                   ttk.Spinbox, ttk.Combobox))
    def bind_shortcuts(self):
        r = self.root
        # Every shortcut is bound twice: on the root toplevel (fires first
        # and returns "break") and via bind_all as a fallback, so keys keep
        # working while a non-modal window (History panel, Histogram,
        # floating dialogs...) has keyboard focus. Handlers return "break",
        # which stops the event chain — nothing ever fires twice.
        shortcuts = [
            ("<Control-z>", self.undo_shortcut),
            ("<Control-Z>", self.undo_shortcut),
            ("<Control-y>", self.redo_shortcut),
            ("<Control-Y>", self.redo_shortcut),
            ("<Control-Shift-Z>", self.redo_shortcut),
            ("<Control-Shift-z>", self.redo_shortcut),
            ("<Control-s>", self.save_shortcut),
            ("<Control-S>", self.save_shortcut),
            ("<Control-Shift-S>", self.save_as_shortcut),
            ("<Control-Shift-s>", self.save_as_shortcut),
            ("<Control-o>", self.open_shortcut),
            ("<Control-O>", self.open_shortcut),
            ("<Control-n>", self.new_image_shortcut),
            ("<Control-N>", self.new_image_shortcut),
            ("<Control-i>", self.image_info_shortcut),
            ("<Control-I>", self.image_info_shortcut),
            ("<Control-Shift-N>", lambda e: self._run_shortcut(self.add_layer, blocked="break")),
            ("<Control-Shift-n>", lambda e: self._run_shortcut(self.add_layer, blocked="break")),
            ("<Control-j>", self.duplicate_layer_shortcut),
            ("<Control-J>", self.duplicate_layer_shortcut),
            ("<Control-Shift-g>", self.toggle_grid_shortcut),
            ("<Control-Shift-G>", self.toggle_grid_shortcut),
            ("<Control-a>", self.select_all_shortcut),
            ("<Control-A>", self.select_all_shortcut),
            ("<Control-d>", self.deselect_shortcut),
            ("<Control-D>", self.deselect_shortcut),
            ("<Control-c>", self.copy_shortcut),
            ("<Control-C>", self.copy_shortcut),
            ("<Control-Shift-C>", self.copy_merged_shortcut),
            ("<Control-Shift-c>", self.copy_merged_shortcut),
            ("<Control-x>", self.cut_shortcut),
            ("<Control-X>", self.cut_shortcut),
            ("<Control-v>", self.paste_shortcut),
            ("<Control-V>", self.paste_shortcut),
            ("<Control-Shift-V>", self.paste_at_cursor_shortcut),
            ("<Control-Shift-v>", self.paste_at_cursor_shortcut),
            ("<Delete>", self.delete_selection_shortcut),
            ("<Escape>", self.cancel_shape),
            ("<Control-0>", self.fit_shortcut),
            ("<Control-1>", lambda e: self.zoom_shortcut(1.0)),
            ("<Control-2>", lambda e: self.zoom_shortcut(2.0)),
            ("<Control-4>", lambda e: self.zoom_shortcut(4.0)),
            # "+"/"−" appear as several keysyms: main-row plus/minus, Shift
            # variants ("plus"/"underscore") and the numpad keysyms
            # KP_Add / KP_Subtract — cover them all
            ("<Control-plus>", lambda e: self.zoom_shortcut(self.zoom * 1.2)),
            ("<Control-equal>", lambda e: self.zoom_shortcut(self.zoom * 1.2)),
            ("<Control-KP_Add>", lambda e: self.zoom_shortcut(self.zoom * 1.2)),
            ("<Control-minus>", lambda e: self.zoom_shortcut(self.zoom / 1.2)),
            ("<Control-underscore>", lambda e: self.zoom_shortcut(self.zoom / 1.2)),
            ("<Control-KP_Subtract>", lambda e: self.zoom_shortcut(self.zoom / 1.2)),
            ("<F5>", self.rebuild_shortcut),
            ("<F11>", lambda e: (self.toggle_fullscreen(), "break")[1]),
            ("<F1>", lambda e: (self.show_shortcuts(), "break")[1]),
            ("<F9>", lambda e: (self.toggle_panels(), "break")[1]),
            ("[", lambda e: self.brush_size_delta(-1)),
            ("]", lambda e: self.brush_size_delta(1)),
            ("{", lambda e: self.brush_size_delta(-5)),
            ("}", lambda e: self.brush_size_delta(5)),
            ("<Left>", lambda e: self.nudge_move(e, -1, 0)),
            ("<Right>", lambda e: self.nudge_move(e, 1, 0)),
            ("<Up>", lambda e: self.nudge_move(e, 0, -1)),
            ("<Down>", lambda e: self.nudge_move(e, 0, 1)),
            # X = swap primary/secondary colors (like classic paint apps)
            ("<x>", lambda e: self._run_shortcut(self.swap_colors)),
            ("<X>", lambda e: self._run_shortcut(self.swap_colors)),
        ]
        for pattern, handler in shortcuts:
            r.bind(pattern, handler)
            r.bind_all(pattern, handler, add="+")
        # Tool hotkeys: bind BOTH letter cases. With Shift held or CapsLock
        # on, the keysym is "B", which <Key-b> never matches — the classic
        # "shortcuts randomly stop working" bug.
        for key, tool in TOOL_HOTKEYS.items():
            for case in (key, key.upper()):
                r.bind(f"<Key-{case}>", lambda e, t=tool: self.tool_hotkey(t, e))
                r.bind_all(f"<Key-{case}>", lambda e, t=tool: self.tool_hotkey(t, e), add="+")
    def new_image_shortcut(self, event):
        return self._run_shortcut(self.new_image_dialog)
    def _run_shortcut(self, action, *args, blocked=None):
        if self.typing_focus():
            return blocked
        action(*args)
        return "break"
    def tool_hotkey(self, tool, event=None):
        if event is not None and (event.state & (CTRL_MASK | ALT_MASK)):
            return None  # plain <Key-x> bindings also match Ctrl/Alt combos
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
        self.brush_size = max(1, min(400, self.brush_size + delta))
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
    def _report_callback_exception(exc, val, tb):
        msg = "".join(traceback.format_exception(exc, val, tb))
        try:
            app.status_label.configure(text=f"ERROR: {val}")
            messagebox.showerror("Drawing Error", msg)
        except Exception:
            print(msg)
    # Author: Ździsław Dupensztyc
    
    root.report_callback_exception = _report_callback_exception
    root.mainloop()
