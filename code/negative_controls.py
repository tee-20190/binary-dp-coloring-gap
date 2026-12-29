"""DP-only negative controls, explicitly separating ledger witness-pinning
integrity controls from mathematical countertests.

Pure Python standard library only. Does not use `assert` so behavior is
identical under both `python -B -S` and `python -B -S -O`.
"""
import dp_a
import dp_b
import dp_verify
import spectrum_a
import spectrum_b
import spectrum_verify


def _require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def run_ledger_pinning_controls():
    """Verify that mutating any single entry in the pinned DP or Spectrum
    reference ledgers is detected and rejected by both independent routes."""
    dp_rejections = 0
    dp_entries = sum(len(row) for row in dp_verify.DATA)
    for route in (dp_a, dp_b):
        reference = route.derive()
        route.accept(dp_verify.DATA, reference)
        for i, row in enumerate(dp_verify.DATA):
            for j in range(len(row)):
                bad = dp_verify.DATA[:]
                bad[i] = row[:]
                bad[i][j] += 1
                try:
                    route.accept(bad, reference)
                except ValueError:
                    dp_rejections += 1
                else:
                    raise ArithmeticError("DP ledger mutation missed")
    _require(dp_entries == 687 and dp_rejections == 1374,
             f"Unexpected DP pinning counts: {dp_entries}, {dp_rejections}")

    spec_rejections = 0
    spec_entries = sum(len(row) for row in spectrum_verify.DATA)
    for route in (spectrum_a, spectrum_b):
        reference = route.derive()
        route.accept(spectrum_verify.DATA, reference)
        for i, row in enumerate(spectrum_verify.DATA):
            for j in range(len(row)):
                bad = [r[:] for r in spectrum_verify.DATA]
                bad[i][j] += 1
                try:
                    route.accept(bad, reference)
                except ValueError:
                    spec_rejections += 1
                else:
                    raise ArithmeticError("Spectrum ledger mutation missed")
    _require(spec_entries == 208 and spec_rejections == 416,
             f"Unexpected Spectrum pinning counts: {spec_entries}, {spec_rejections}")

    return (
        f"[Ledger Witness-Pinning Integrity Controls] PASS. "
        f"DP: {dp_entries} mutated entries -> {dp_rejections} route rejections (2 routes). "
        f"Spectrum: {spec_entries} mutated entries -> {spec_rejections} route rejections (2 routes)."
    )


def run_mathematical_countertests():
    """Verify genuine mathematical counterexamples without accessing any ledger:
    1. All 40 single-incidence polarity flips of the 10-edge BK k=4 gadget fail
       to cover {0,1}^8 and are independently rejected by both DP routes.
    2. Across all 255 nonempty subsets E of F_2^3, j=2 fails the Section 3.1
       energy inequality on 28 subsets (confirming odd j>=3 is necessary).
    3. Restricting Section 7 packing centres to Y instead of 3Y fails to cover
       3Y by Z + 2Y on 224 maximal packings (confirming 3Y is necessary).
    """
    dp_bad_a = dp_a.broken()
    dp_bad_b = dp_b.broken()
    _require(dp_bad_a == 40 and dp_bad_b == 40,
             f"Unexpected invalid DP cover rejection counts: {dp_bad_a}, {dp_bad_b}")

    spec_bad_a = spectrum_a.broken()
    spec_bad_b = spectrum_b.broken()
    _require(spec_bad_a == (28, 224) and spec_bad_b == (28, 224),
             f"Unexpected Spectrum countertest counts: {spec_bad_a}, {spec_bad_b}")

    return (
        f"[Mathematical Countertests] PASS. "
        f"40 invalid single-flip DP covers -> {dp_bad_a + dp_bad_b} independent noncoverage rejections; "
        f"28 failures of j=2 energy replacement (2 routes); "
        f"224 failures of restricting Section 7 centres to Y instead of 3Y (2 routes)."
    )


def run():
    s1 = run_ledger_pinning_controls()
    s2 = run_mathematical_countertests()
    return s1 + "\n" + s2


if __name__ == "__main__":
    print(run())
