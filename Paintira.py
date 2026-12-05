
import tkinter as tk
from tkinter import colorchooser, filedialog, messagebox
from PIL import Image, ImageDraw, ImageTk, ImageOps
# Author: Ździsław Dupensztyc

class Paintira:
    def __init__(self, root):
        self.root = root
        self.root.title("Paintira - Graphic Editor")
        self.root.geometry("1100x750")
        self.root.minsize(900, 650)

        self.color = "black"
        self.brush_size = 5
        self.tool = "brush"

        self.canvas_width = 800
        self.canvas_height = 600

        self.image = Image.new("RGB", (self.canvas_width, self.canvas_height), "white")
        self.draw = ImageDraw.Draw(self.image)

        self.undo_stack = []
        self.redo_stack = []

        self.last_x = None
        self.last_y = None
        self.start_x = None
        self.start_y = None

        self.setup_ui()
        self.display_image()

        self.root.bind("<Control-z>", lambda e: self.undo())
        self.root.bind("<Control-y>", lambda e: self.redo())
        self.root.bind("<Control-s>", lambda e: self.save_image())
        self.root.bind("<Control-o>", lambda e: self.open_image())

    def setup_ui(self):
        self.toolbar = tk.Frame(
            self.root,
            width=220,
            bg="#dddddd",
            relief=tk.RAISED,
            borderwidth=2
        )
        self.toolbar.pack(side=tk.LEFT, fill=tk.Y)
        self.toolbar.pack_propagate(False)

        tk.Label(
            self.toolbar,
            text="PAINTIRA",
            bg="#dddddd",
            font=("Arial", 18, "bold")
        ).pack(pady=15)

        tk.Label(
            self.toolbar,
            text="Drawing Tools",
            bg="#dddddd",
            font=("Arial", 11, "bold")
        ).pack(pady=5)

        tools = [
            ("Brush", "brush"),
            ("Eraser", "eraser"),
            ("Line", "line"),
            ("Rectangle", "rectangle"),
            ("Ellipse", "ellipse")
        ]

        for name, tool in tools:
            tk.Button(
                self.toolbar,
                text=name,
                command=lambda t=tool: self.select_tool(t)
            ).pack(pady=3, padx=15, fill=tk.X)

        tk.Label(
            self.toolbar,
            text="Brush Size:",
            bg="#dddddd"
        ).pack(pady=(15, 0))

        self.size_slider = tk.Scale(
            self.toolbar,
            from_=1,
            to=50,
            orient=tk.HORIZONTAL,
            command=self.change_brush_size
        )
        self.size_slider.set(self.brush_size)
        self.size_slider.pack(padx=10, fill=tk.X)

        tk.Button(
            self.toolbar,
            text="Choose Colour",
            command=self.choose_color
        ).pack(pady=5, padx=15, fill=tk.X)

        self.color_preview = tk.Label(
            self.toolbar,
            text="Current Colour",
            bg=self.color,
            fg="white",
            height=2
        )
        self.color_preview.pack(pady=5, padx=15, fill=tk.X)

        tk.Label(
            self.toolbar,
            text="Editing",
            bg="#dddddd",
            font=("Arial", 11, "bold")
        ).pack(pady=(15, 5))

        tk.Button(
            self.toolbar,
            text="Undo (Ctrl+Z)",
            command=self.undo
        ).pack(pady=3, padx=15, fill=tk.X)

        tk.Button(
            self.toolbar,
            text="Redo (Ctrl+Y)",
            command=self.redo
        ).pack(pady=3, padx=15, fill=tk.X)

        tk.Label(
            self.toolbar,
            text="File",
            bg="#dddddd",
            font=("Arial", 11, "bold")
        ).pack(pady=(15, 5))

        tk.Button(
            self.toolbar,
            text="Open Image (Ctrl+O)",
            command=self.open_image
        ).pack(pady=3, padx=15, fill=tk.X)

        tk.Button(
            self.toolbar,
            text="Save As (Ctrl+S)",
            command=self.save_image
        ).pack(pady=3, padx=15, fill=tk.X)

        tk.Button(
            self.toolbar,
            text="Fill Background",
            command=self.fill_background
        ).pack(pady=3, padx=15, fill=tk.X)

        tk.Button(
            self.toolbar,
            text="Clear Canvas",
            command=self.clear_canvas
        ).pack(pady=3, padx=15, fill=tk.X)

        self.canvas = tk.Canvas(
            self.root,
            width=self.canvas_width,
            height=self.canvas_height,
            bg="white",
            cursor="cross"
        )
        self.canvas.pack(
            side=tk.RIGHT,
            expand=True,
            fill=tk.BOTH,
            padx=10,
            pady=10
        )

        self.canvas.bind("<Button-1>", self.start_paint)
        self.canvas.bind("<B1-Motion>", self.paint)
        self.canvas.bind("<ButtonRelease-1>", self.stop_paint)

    def display_image(self):
        self.photo = ImageTk.PhotoImage(self.image)
        self.canvas.delete("all")
        self.canvas.create_image(
            0, 0,
            anchor=tk.NW,
            image=self.photo
        )

    def save_history(self):
        self.undo_stack.append(self.image.copy())

        if len(self.undo_stack) > 30:
            self.undo_stack.pop(0)

        self.redo_stack.clear()

    def undo(self):
        if self.undo_stack:
            self.redo_stack.append(self.image.copy())
            self.image = self.undo_stack.pop()
            self.draw = ImageDraw.Draw(self.image)
            self.display_image()

    def redo(self):
        if self.redo_stack:
            self.undo_stack.append(self.image.copy())
            self.image = self.redo_stack.pop()
            self.draw = ImageDraw.Draw(self.image)
            self.display_image()

    def select_tool(self, tool):
        self.tool = tool

    def choose_color(self):
        color = colorchooser.askcolor(title="Choose Colour")

        if color[1]:
            self.color = color[1]
            self.color_preview.config(bg=self.color)

    def change_brush_size(self, value):
        self.brush_size = int(float(value))

    def start_paint(self, event):
        x = max(0, min(event.x, self.canvas_width))
        y = max(0, min(event.y, self.canvas_height))

        self.save_history()

        self.start_x = x
        self.start_y = y
        self.last_x = x
        self.last_y = y

        if self.tool in ("brush", "eraser"):
            color = "white" if self.tool == "eraser" else self.color
            r = self.brush_size / 2

            self.draw.ellipse(
                (x-r, y-r, x+r, y+r),
                fill=color
            )

            self.canvas.create_oval(
                x-r, y-r, x+r, y+r,
                fill=color,
                outline=color,
                tags="stroke"
            )

    def paint(self, event):
        if self.last_x is None:
            return

        x = max(0, min(event.x, self.canvas_width))
        y = max(0, min(event.y, self.canvas_height))

        if self.tool in ("brush", "eraser"):
            color = "white" if self.tool == "eraser" else self.color

            self.draw.line(
                (self.last_x, self.last_y, x, y),
                fill=color,
                width=self.brush_size
            )

            r = self.brush_size / 2

            self.draw.ellipse(
                (x-r, y-r, x+r, y+r),
                fill=color
            )

            self.canvas.create_line(
                self.last_x, self.last_y, x, y,
                fill=color,
                width=self.brush_size,
                capstyle=tk.ROUND,
                smooth=True,
                tags="stroke"
            )

        elif self.tool in ("line", "rectangle", "ellipse"):
            self.canvas.delete("preview")

            if self.tool == "line":
                self.canvas.create_line(
                    self.start_x, self.start_y, x, y,
                    fill=self.color,
                    width=self.brush_size,
                    tags="preview"
                )

            elif self.tool == "rectangle":
                self.canvas.create_rectangle(
                    self.start_x, self.start_y, x, y,
                    outline=self.color,
                    width=self.brush_size,
                    tags="preview"
                )

            elif self.tool == "ellipse":
                self.canvas.create_oval(
                    self.start_x, self.start_y, x, y,
                    outline=self.color,
                    width=self.brush_size,
                    tags="preview"
                )

        self.last_x = x
        self.last_y = y

    def stop_paint(self, event):
        if self.last_x is None:
            return

        x = max(0, min(event.x, self.canvas_width))
        y = max(0, min(event.y, self.canvas_height))

        if self.tool == "line":
            self.draw.line(
                (self.start_x, self.start_y, x, y),
                fill=self.color,
                width=self.brush_size
            )

        elif self.tool == "rectangle":
            self.draw.rectangle(
                (self.start_x, self.start_y, x, y),
                outline=self.color,
                width=self.brush_size
            )

        elif self.tool == "ellipse":
            self.draw.ellipse(
                (self.start_x, self.start_y, x, y),
                outline=self.color,
                width=self.brush_size
            )

        self.last_x = None
        self.last_y = None
        self.canvas.delete("preview")
        self.display_image()

    def clear_canvas(self):
        self.save_history()

        self.image = Image.new(
            "RGB",
            (self.canvas_width, self.canvas_height),
            "white"
        )

        self.draw = ImageDraw.Draw(self.image)
        self.display_image()

    def fill_background(self):
        self.save_history()

        self.image.paste(
            self.color,
            (0, 0, self.canvas_width, self.canvas_height)
        )

        self.draw = ImageDraw.Draw(self.image)
        self.display_image()

    def open_image(self):
        file_path = filedialog.askopenfilename(
            filetypes=[
                ("Image Files", "*.png *.jpg *.jpeg *.bmp *.gif"),
                ("All Files", "*.*")
            ]
        )

        if file_path:
            try:
                new_image = Image.open(file_path).convert("RGB")

                self.save_history()

                new_image = ImageOps.contain(
                    new_image,
                    (self.canvas_width, self.canvas_height)
                )

                background = Image.new(
                    "RGB",
                    (self.canvas_width, self.canvas_height),
                    "white"
                )

                x = (self.canvas_width - new_image.width) // 2
                y = (self.canvas_height - new_image.height) // 2

                background.paste(new_image, (x, y))

                self.image = background
                self.draw = ImageDraw.Draw(self.image)

                self.display_image()

            except Exception as e:
                messagebox.showerror("Error", str(e))

    def save_image(self):
        file_path = filedialog.asksaveasfilename(
            defaultextension=".png",
            filetypes=[
                ("PNG Image", "*.png"),
                ("JPEG Image", "*.jpg"),
                ("BMP Image", "*.bmp")
            ]
        )

        if file_path:
            try:
                self.image.save(file_path)

                messagebox.showinfo(
                    "Paintira",
                    "Image saved successfully!"
                )

            except Exception as e:
                messagebox.showerror("Error", str(e))

# Author: Ździsław Dupensztyc
if __name__ == "__main__":
    root = tk.Tk()
    app = Paintira(root)
    root.mainloop()
