# Paintira 1.2

A cozy, professional digital painting studio for Python — pressure-sensitive
brushes, 44 tools, 61 filters, layered documents, selections, symmetry
painting, frame-by-frame animation, plugins and a frosted-glass interface
with 8 built-in themes.

![Editor](docs/screenshots/editor.png)

## Run

```bash
pip install -r requirements.txt
python main.py
# or: pip install .  then:  paintira
```

Requires Python 3.11+, PySide6, NumPy, OpenCV and Pillow.

## Highlights

- **44 tools** — selection (rect, ellipse, lasso, magic wand, by-colour),
  painting (brush, pencil, eraser, airbrush, smudge, clone, dodge/burn,
  blur/sharpen/saturate, liquify, pinch), fill, pattern fill, gradient,
  colour picker, 16 shapes (rect, rounded rect, ellipse, triangle, diamond,
  pentagon, hexagon, star, heart, arrow, cross, moon, speech bubble,
  polygon, line, curve), text, move, crop, transform, pan, zoom, canvas rotation.
- **61 filters** in 5 menu groups (Blur & Sharpen, Color, Edges & Light,
  Artistic, Distort) plus adjustment dialogs: Levels, Curves, Hue/Saturation,
  Brightness/Contrast, Color Balance, Channel Mixer.
- **18 blend modes** incl. Vivid Light, Pin Light and Hard Mix.
- **Brush engine** — per-dab pressure interpolation, spacing carry-over,
  jitter/scatter, dual-brush, rope stabiliser, hold-to-spray airbrush,
  30 presets (8 fully customisable via the Brush Editor), wet-edge dabs.
- **Layers & history** — delta-compressed undo (only changed bounding boxes
  are stored; structural changes fall back to full snapshots), per-layer
  opacity/blend/alpha-lock, thumbnails, merge/flatten.
- **Canvas** — region-composite display cache (drawing stays fluid even at
  2048×2048), rulers, grid, guides, onion skin, symmetry (mirror/radial).
- **Animation** — frames with per-frame delay, onion skin, GIF export.
- **Project IO** — `.ptra` projects (with embedded thumbnail + selection),
  import/export PNG, JPG, WebP, BMP, TGA, PPM, GIF (and PSD via `psd-tools`).
- **Plugins** — drop Python files into `~/.paintira/plugins/` (or
  `plugins_examples/` here) exposing `register(api)`; see
  `plugins_examples/warm_glow.py`. Plugin filters appear in the Filter menu.
- **Interface** — frosted-glass look over a painted wallpaper, 8 themes,
  welcome screen with recent documents, Ctrl+K command palette, Focus mode
  (Ctrl+Shift+F), F11 fullscreen, dockable Studio Panels.
- **Content pack (~50 MB)** — 9 large sample artworks (2048px), 2 demo
  projects (a layered sunset scene and a 3-frame animated night coast,
  one click from the welcome screen), and 16 PNG pattern tiles in
  `textures/patterns/` that auto-load into the pattern-fill menu
  (drop your own PNGs there and they appear too).

## 1.2 fixes (rapid-stroke lag)

- Rapidly interrupted strokes (short stripes in quick succession) no longer
  freeze the workspace. Root cause: every stroke release invalidated the
  whole canvas (next paint recomposited the entire document), synchronously
  recomputed the Info histogram from another full composite, and ran a
  full-frame diff for the undo delta — ~888 ms of stall per stroke end on a
  2048² canvas. Now the canvas reports the painted rect with its change
  signal and only that rect is re-invalidated, History diffs only the
  painted region (with a guard band that falls back to an exact full diff),
  and the histogram is deferred to a timer and skipped while the Info panel
  is hidden. Measured: ~11 ms per stroke end, exact undo/redo preserved.
- Help → About replaced with Help → Credits (Developer: Ździsław Dupensztyc;
  Beta Testers: Axel, VeKo).
- Version numbering is now 1.2.

## 3.1.1 fixes (startup & title bar)

- Frameless window with a custom title bar that follows the active theme:
  app mark, document title (with unsaved-changes asterisk), minimise /
  maximise / restore / close glyph buttons (close highlights in the theme
  danger colour). Drag the bar to move, double-click to maximise; edges and
  corners resize via the system resize. Focus mode hides the whole chrome.
- Startup geometry is clamped to the screen and centred — the window no
  longer opens overflowing/cut off on smaller displays.
- The welcome screen now lives in the central stack and is centred on both
  axes (and scrolls gracefully in tiny windows) instead of being shifted to
  the side by the dock widths.

## 3.1.0 fixes (drawing lag & friends)

An extensive bug hunt after 3.0.0 found and fixed:

- **Severe drawing lag**: `paintEvent` recomposited the *entire visible
  canvas* on every paint — including every hover mouse-move
  (~330 ms per hover at 2048², ~88M px for 20 moves). Repaints now only
  flush dirty regions: hover moves composite **0 px**, a 40-move stroke
  at 2048² costs ~0.35M px total (~150 ms vs ~12.7 s before).
- **Cursor ghost trail**: the brush-outline hover repaint used an 8×8 px
  box, so the (often much larger) outline ellipse was never erased —
  every hover position left a permanent ring. Hover now repaints the
  full outline rect at the old *and* new positions, and brush-size
  changes refresh the outline immediately.
- **Clone Stamp crash**: clicking it before ever Alt-clicking a source
  raised `TypeError` on a None source. The first click now adopts that
  point as the source.
- **Dead keyboard shortcuts**: window letter shortcuts called
  `QGuiApplication.focusWidget()` (does not exist) and raised
  `AttributeError` on every keypress. Fixed to `QApplication`.
- Plus: marching-ants/shape/gradient/lasso/crop drags repaint only dirty
  rects, transform drags warp a downscaled preview, onion-skin/preview
  image conversions are cached, rulers repaint only when their strip is
  dirty, stylus events can't double-stamp via synthesized mouse events,
  and **Space-drag panning** works as documented.

## Keyboard

| Key | Action |
|---|---|
| B / P / E / G / I … | jump to tools (shown in tooltips & Help → Shortcuts) |
| `[` / `]` | brush size down/up |
| X / D | swap colours / default black-on-white |
| Ctrl+Z / Ctrl+Y | undo / redo |
| Ctrl+K | command palette |
| Ctrl+Shift+F | Focus mode |
| F11 | fullscreen |
| Space (drag) | pan canvas |

## Architecture

```
paintira/
  core/       document, delta history, settings
  layers/     layer model + 18-mode float compositor
  painting/   brush engine, presets, patterns, gradients
  tools/      tool catalogue + low-level RGBA ops
  selection/  mask algebra (feather, grow, border, wand…)
  imaging/    adjustments (LUT/curves/mixer) + 61 filters
  colors/     HSV/HSL, harmonies, palette sets
  canvas/     viewport transform + the canvas widget (44 tools)
  animation/  frames
  fileio/     .ptra projects, image import/export
  design/     theme tokens (8), glass stylesheet, stroke icons, wallpaper
  ui/         main window, panels, dialogs, command palette
  plugins/    plugin manager + API
tests/        89 pytest tests (core, colour/filters, canvas tools, IO, UI,
              3.1 regressions, content pack)
textures/patterns/  16 PNG pattern tiles (auto-loaded at startup)
samples/      9 artworks (samples/art) + 2 demo projects (samples/projects)
plugins_examples/  two sample plugins (loaded by default)
docs/screenshots/  welcome / editor / focus captures
```

## Verification (1.2: 103 tests, incl. rapid-stroke/title-bar regressions)

- `pytest tests/` — **89 passed**
- Probe batteries (run during the 3.1 bug hunt, now partly encoded as
  regression tests): all **44 tools** end-to-end (0 display mismatches,
  undo restores originals), **23 edge cases**, **12 window-level cases**,
  **14 behaviour cases** — all passing
- Hover-move probe at 2048²: 20 moves = **0 composited pixels, ~7 ms**
  of paint time (3.0.0: 88M px, ~6.5 s); 40-move stroke ≈ 150 ms total
  (3.0.0: ~12.7 s)
- Smoke run: welcome (with sample buttons) → new document → strokes /
  shapes / gradient → palette → theme switch → Focus mode → filter +
  undo → `.ptra` roundtrip

Screenshots: [welcome](docs/screenshots/welcome.png) ·
[editor](docs/screenshots/editor.png) · [focus](docs/screenshots/focus.png)
