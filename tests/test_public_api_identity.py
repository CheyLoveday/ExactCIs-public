"""Focused checks for the public API differential corpus definition."""

from __future__ import annotations

from pathlib import Path

import pytest

from exactcis import __version__

_ROOT = Path(__file__).parents[1]
if not (_ROOT / "tools").is_dir():
    pytest.skip("tools/ not shipped in the public sdist", allow_module_level=True)

from tools.compare_public_api_identity import assert_byte_identical  # noqa: E402
from tools.public_api_identity import snapshot  # noqa: E402


def test_public_api_differential_corpus_has_all_expected_calls() -> None:
    """Keep the installed-artifact byte comparison broad and public-only."""
    corpus = snapshot()
    assert corpus["package_version"] == __version__
    assert [item["name"] for item in corpus["calls"]] == [
        "exact_ci_conditional",
        "exact_ci_midp",
        "exact_ci_minlike_anchor",
        "exact_ci_blaker_anchor",
        "ci_wald",
        "ci_wald_haldane",
        "ci_score_rr_large_anchor",
        "ci_wald_rr",
        "compute_or_with_policy_fixed_margin",
        "compute_or_with_policy_fixed_margin_midp",
        "compute_or_with_policy_fixed_margin_minlike",
        "compute_or_with_policy_fixed_margin_blaker",
        "compute_or_with_policy_cohort",
        "compute_rr_with_policy_score",
        "compute_rr_with_policy_wald",
        "compute_pooled_or",
    ]


def test_api_comparison_binds_the_selected_baseline_release() -> None:
    reference = {"package_version": "1.1.2", "calls": [{"result": "stable"}]}
    candidate = {"package_version": "1.2.0", "calls": reference["calls"]}
    assert_byte_identical(candidate, reference, reference_version="1.1.2")
    with pytest.raises(AssertionError, match="did not report exactcis 1.1.0"):
        assert_byte_identical(candidate, reference)
    with pytest.raises(AssertionError, match="differs from installed exactcis==1.1.2"):
        assert_byte_identical(
            {**candidate, "calls": []}, reference, reference_version="1.1.2"
        )
