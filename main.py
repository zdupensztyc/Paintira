#!/usr/bin/env python3
"""Launch Paintira 1.2."""
import sys
import traceback
from pathlib import Path


def _report_failure(text):
    try:
        log = Path(__file__).resolve().parent / "paintira-error.log"
        log.write_text(text, encoding="utf-8")
    except Exception:
        pass
    try:
        import ctypes
        ctypes.windll.user32.MessageBoxW(
            0, "Paintira nie uruchomił się poprawnie.\n\n" + text[-1200:],
            "Paintira — błąd uruchomienia", 0x10)
    except Exception:
        print(text, file=sys.stderr)


def _hook(tp, val, tb):
    _report_failure("".join(traceback.format_exception(tp, val, tb)))


if __name__ == "__main__":
    sys.excepthook = _hook
    try:
        from paintira.application import create_app
        app, window = create_app(sys.argv)
        window.show()
        sys.exit(app.exec())
    except Exception:
        # Never die silently: under pythonw.exe there is no console.
        _report_failure(traceback.format_exc())
        sys.exit(1)
