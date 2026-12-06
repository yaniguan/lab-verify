"""Regression tests for caller nonce sets, SQL skeleton false rejects, protocol path hashing and `now_unix`."""

from __future__ import annotations

import hashlib
from pathlib import Path
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lab_verify import (  # noqa: E402
    ACTION_ALLOW,
    ACTION_BLOCK,
    FastHardwareInterlock,
    check_hardware_command_interlock,
    compute_protocol_sha256,
    screen_sql_static_fast,
)
from lab_verify.fast_interlock import RULE_CODE_SQL_OR_MCP_FAULT  # noqa: E402
from lab_verify.mcp_gate import _infer_static_proof_and_bounds  # noqa: E402
from lab_verify.sql_gate import build_db, gate  # noqa: E402

SECRET = "regression-nonce-secret"
PSHA = "b" * 64

OPENTRONS_PY = '''metadata = {
    "protocolName": "Routine Plate Transfer",
    "apiLevel": "2.16",
}


def run(protocol):
    plate = protocol.load_labware('corning_96_wellplate_360ul_flat', 1)
    reservoir = protocol.load_labware('nest_12_reservoir_15ml', 2)
    tips = protocol.load_labware('opentrons_96_tiprack_300ul', 4)
    pipette_left = protocol.load_instrument('p300_single_gen2', 'left', tip_racks=[tips])
    pipette_left.transfer(100, reservoir["A1"], plate["A1"], new_tip='once')
'''


def _token_cmd(nonce: str = "n1") -> dict[str, object]:
    minter = FastHardwareInterlock(mcp_secret_key=SECRET)
    tok = minter.mint_fast_mcp_token(nonce=nonce, protocol_sha256=PSHA)
    return {
        "op": "transfer",
        "source": "res:1",
        "dest": "plate:A1",
        "volume_ul": 50.0,
        "fast_mcp_token": tok,
        "actual_protocol_sha256": PSHA,
    }


def test_empty_caller_nonce_set_is_used_and_blocks_replay() -> None:
    cmd = _token_cmd()
    seen: set[str] = set()
    d1 = check_hardware_command_interlock(
        cmd, mcp_secret_key=SECRET, consumed_nonces=seen, record_nonce=True
    )
    assert d1.action == ACTION_ALLOW
    assert seen == {"n1"}

    d2 = check_hardware_command_interlock(
        cmd, mcp_secret_key=SECRET, consumed_nonces=seen, record_nonce=True
    )
    assert d2.action == ACTION_BLOCK
    assert d2.rule == "hw_sql_or_mcp_fault"
    assert seen == {"n1"}


def test_blob_literal_query_passes_static_screen_and_gate() -> None:
    sql = "SELECT name FROM instruments WHERE id = X'01'"
    assert screen_sql_static_fast(sql)[0] is None
    layer, _ = gate(build_db(), sql)
    assert layer is None


def test_mixed_case_limit_subquery_passes_gate() -> None:
    sql = "SELECT e.id FROM experiments e, (SELECT id FROM instruments LiMiT 1) i"
    assert screen_sql_static_fast(sql)[0] is None
    layer, _ = gate(build_db(), sql)
    assert layer is None
    # A large mixed-case LIMIT remains an unconstrained Cartesian join.
    bad = "SELECT e.id FROM experiments e, (SELECT id FROM instruments LiMiT 100) i"
    assert screen_sql_static_fast(bad)[0] == 2


def test_raw_sql_still_reports_real_parse_errors() -> None:
    layer, reason, _ = screen_sql_static_fast("SELECT X'01' AS b, AVG(yield_pct FROM experiments")
    assert layer == 0
    assert reason


def test_protocol_path_with_inline_like_prefix_is_read_as_file(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    proto = tmp_path / "metadata_protocol.py"
    proto.write_text(OPENTRONS_PY, encoding="utf-8")
    monkeypatch.chdir(tmp_path)

    file_sha = compute_protocol_sha256(proto)
    assert compute_protocol_sha256("metadata_protocol.py") == file_sha
    assert file_sha != hashlib.sha256(b"metadata_protocol.py").hexdigest()

    proved, _ = _infer_static_proof_and_bounds("metadata_protocol.py")
    proved_path, _ = _infer_static_proof_and_bounds(proto)
    assert proved is proved_path is True


def test_inline_prefix_string_without_file_is_still_hashed_as_text(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.chdir(tmp_path)
    s = "metadata_missing.py"
    assert compute_protocol_sha256(s) == hashlib.sha256(s.encode("utf-8")).hexdigest()


@pytest.mark.parametrize("bad_now", [None, "1200", float("nan"), float("inf"), True])
def test_bad_now_unix_with_fast_token_blocks_instead_of_raising(bad_now: object) -> None:
    gate_ = FastHardwareInterlock(mcp_secret_key=SECRET)
    cmd = {**_token_cmd(), "now_unix": bad_now}

    d = gate_.check_command(cmd, record_nonce=True)
    assert d.action == ACTION_BLOCK
    assert d.rule == "hw_sql_or_mcp_fault"
    assert "n1" not in gate_.consumed_nonces

    assert gate_.normalize_packet(cmd).sql_and_mcp_ok is False
    batch = gate_.check_batch([cmd], backend="python", record_nonce=True)
    assert list(batch.rule_codes) == [RULE_CODE_SQL_OR_MCP_FAULT]
    assert "n1" not in gate_.consumed_nonces


def test_valid_now_unix_with_fast_token_still_allows() -> None:
    gate_ = FastHardwareInterlock(mcp_secret_key=SECRET)
    for i, now in enumerate((1200, 1200.0)):
        d = gate_.check_command({**_token_cmd(f"ok{i}"), "now_unix": now}, record_nonce=True)
        assert d.action == ACTION_ALLOW
