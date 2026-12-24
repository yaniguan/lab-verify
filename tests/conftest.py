"""Shared pytest fixtures."""

from __future__ import annotations

import importlib
import os
from pathlib import Path
import sys
from types import ModuleType

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
# Sibling checkout used by the `lean-mcp/v1` cross-repo wire tests (`../stepbot`).
STEPBOT_ROOT = Path(os.environ.get("STEPBOT_ROOT", str(REPO_ROOT.parent / "stepbot"))).resolve()


@pytest.fixture(autouse=True)
def _llm_model_env(monkeypatch):
    """LLM backends need an explicit model; tests use a neutral placeholder name."""
    monkeypatch.setenv("LLM_MODEL", "test-model")


def stepbot_required() -> bool:
    """`REQUIRE_STEPBOT=1` turns a missing or unimportable sibling stepbot into a test failure."""
    return os.environ.get("REQUIRE_STEPBOT", "").strip() == "1"


def load_sibling_stepbot(root: Path | None = None) -> tuple[ModuleType | None, str]:
    """Import `stepbot` from the sibling checkout; return `(module, "")` or `(None, reason)`."""
    root = STEPBOT_ROOT if root is None else root
    src = root / "src"
    if not (src / "stepbot").is_dir():
        return None, f"sibling stepbot checkout not found at {root}"
    if str(src) not in sys.path:
        sys.path.insert(0, str(src))
    try:
        module = importlib.import_module("stepbot")
    except ImportError as exc:
        # Drop half-imported submodules so a later import attempt starts clean.
        for name in [m for m in sys.modules if m == "stepbot" or m.startswith("stepbot.")]:
            del sys.modules[name]
        return None, f"sibling stepbot at {root} is not importable ({exc}); install its requirements"
    return module, ""


@pytest.fixture
def sibling_stepbot() -> ModuleType | None:
    """Sibling `stepbot` module, or None when it is absent or its dependencies are missing.

    With `REQUIRE_STEPBOT=1` (set by CI after checking out and installing stepbot), an
    unavailable sibling fails the test instead of silently taking the fallback path.
    """
    module, reason = load_sibling_stepbot()
    if module is None and stepbot_required():
        pytest.fail(f"REQUIRE_STEPBOT=1 set, but {reason}")
    return module
