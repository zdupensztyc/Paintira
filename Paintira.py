
import tkinter as tk
from tkinter import colorchooser, filedialog, messagebox
from PIL import Image, ImageDraw
# Author: Ździsław Dupensztyc
class Paintira:
    def __init__(self, root):
        self.root = root
        self.root.title("Paintira")
        self.root.geometry("1000x700")

        self.color = "black"
        self.brush_size = 5
        self.last_x = None
        self.last_y = None

        self.canvas_width = 800
        self.canvas_height = 600

        self.image = Image.new(
            "RGB",
            (self.canvas_width, self.canvas_height),
            "white"
        )
        self.draw = ImageDraw.Draw(self.image)

        self.setup_ui()

    def setup_ui(self):
        self.toolbar = tk.Frame(
            self.root,
            width=200,
            bg="#ddd",
            relief=tk.RAISED,
            borderwidth=2
        )
        self.toolbar.pack(side=tk.LEFT, fill=tk.Y)

        tk.Label(
            self.toolbar,
            text="Paintira",
            bg="#ddd",
            font=("Arial", 12, "bold")
        ).pack(pady=10)

        tk.Button(
            self.toolbar,
            text="Choose colour",
            command=self.choose_color
        ).pack(pady=5, padx=10, fill=tk.X)

        tk.Label(
            self.toolbar,
            text="Brush Size:",
            bg="#ddd"
        ).pack(pady=(10, 0))

        self.size_slider = tk.Scale(
            self.toolbar,
            from_=1,
            to=50,
            orient=tk.HORIZONTAL,
            command=self.change_brush_size
        )
        self.size_slider.set(self.brush_size)
        self.size_slider.pack(pady=5, padx=10, fill=tk.X)

        tk.Button(
            self.toolbar,
            text="Clear",
            command=self.clear_canvas
        ).pack(pady=5, padx=10, fill=tk.X)

        tk.Button(
            self.toolbar,
            text="Save as...",
            command=self.save_image
        ).pack(pady=5, padx=10, fill=tk.X)

        self.canvas = tk.Canvas(
            self.root,
            width=self.canvas_width,
            height=self.canvas_height,
            bg="white"
        )
        self.canvas.pack(side=tk.RIGHT, expand=True, fill=tk.BOTH)

        self.canvas.bind("<Button-1>", self.paint)
        self.canvas.bind("<B1-Motion>", self.paint)
        self.canvas.bind("<ButtonRelease-1>", self.stop_paint)

    def choose_color(self):
        color = colorchooser.askcolor(title="Wybierz kolor")
        if color[1]:
            self.color = color[1]

    def change_brush_size(self, val):
        self.brush_size = int(float(val))

    def paint(self, event):
        x, y = event.x, event.y
        r = self.brush_size / 2

        if self.last_x is not None:
            self.canvas.create_line(
                self.last_x, self.last_y, x, y,
                fill=self.color,
                width=self.brush_size,
                capstyle=tk.ROUND,
                smooth=True
            )

            self.draw.line(
                (self.last_x, self.last_y, x, y),
                fill=self.color,
                width=self.brush_size
            )

        self.canvas.create_oval(
            x-r, y-r, x+r, y+r,
            fill=self.color,
            outline=self.color
        )

        self.draw.ellipse(
            (x-r, y-r, x+r, y+r),
            fill=self.color
        )

        self.last_x = x
        self.last_y = y

    def stop_paint(self, event):
        self.last_x = None
        self.last_y = None

    def clear_canvas(self):
        self.canvas.delete("all")

        self.image = Image.new(
            "RGB",
            (self.canvas_width, self.canvas_height),
            "white"
        )
        self.draw = ImageDraw.Draw(self.image)

    def save_image(self):
        file_path = filedialog.asksaveasfilename(
            defaultextension=".png",
            filetypes=[
                ("PNG files", "*.png"),
                ("JPEG files", "*.jpg"),
                ("All files", "*.*")
            ]
        )

        if file_path:
            try:
                self.image.save(file_path)
                messagebox.showinfo(
                    "Zapisywanie",
                    "Obraz został zapisany pomyślnie!"
                )
            except Exception as e:
                messagebox.showerror("Błąd", str(e))

# Author: Ździsław Dupensztyc
if __name__ == "__main__":
    root = tk.Tk()
    app = Paintira(root)
    root.mainloop()
