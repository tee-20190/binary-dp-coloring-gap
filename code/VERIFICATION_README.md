# Verification Suite (`code/`) — Binary DP-Colouring Additive Gap

This directory is a self-contained, **pure Python standard-library** verification suite scoped strictly to the binary DP-colouring and distinct-support $k$-CNF manuscript (`../paper.md` / `../src/paper.tex`). No third-party packages are required, and no `assert` statements are relied upon so execution is identical under both standard and optimized Python modes.

## Quick Clean-Room Replay

```bash
python -B -S verify_dp.py
python -B -S -O verify_dp.py
```

Both invocations must exit with status code `0` (`RC=0`).

## Scope & Honest Separation of Controls

Finite computation verifies exact finite witnesses, exact algebraic identities, exhaustive small-parameter cases, and explicit analytic constant chains; it does **not** constitute a machine-checked proof of the asymptotic $c k^{1/3}$ or $\Omega(\log k)$ theorems, which rest on the written proof (and on `[GGMT]` for the $k^{1/3}$ rate) and are formalized in `../lean/`, where the published formalization `teorth/pfr` supplies the polynomial Freiman–Ruzsa theorem for the $k^{1/3}$ rate.

We explicitly separate **integrity/pinning controls** from **mathematical countertests**:

1. **Dual-Route Exact DP & Spectrum Verification (`dp_a.py`, `dp_b.py`, `dp_verify.py`, `spectrum_a.py`, `spectrum_b.py`, `spectrum_verify.py`):**
   - Two independent implementations (`*_a.py` and `*_b.py`) compute every exact integer invariant (Fourier transforms of the 10-edge $k=4$ gadget, $k=3$ perfect split, and $k=2$ unary 6-clause witness; all 512 normalized $3 \times 3$ sign arrays; all 5,632 systematic affine spaces for $(n,q) \in \{(2,3),(3,3),(4,2)\}$; all 1,870 quotient compression cases; 54 scaled Chebyshev polynomials for $k \in \{16,17,23,32,47,64\}$; all 255 nonempty supports in $\mathbb{F}_2^3$ for odd walk energies, sign moments, Petridis minimal growth, and Ruzsa $3Y$ packings) and cross-check against each other and the pinned ledger.
2. **Ledger Witness-Pinning Integrity Controls (`negative_controls.py` -> `run_ledger_pinning_controls`):**
   - Mutates each of the 687 DP ledger entries (1,374 rejections across both routes) and each of the 208 Spectrum ledger entries (416 rejections across both routes) to confirm zero silent drift in the reference ledgers. *These test data pinning, not mathematical theorems.*
3. **Mathematical Countertests (`negative_controls.py` -> `run_mathematical_countertests`):**
   - *Without accessing any ledger*, verifies genuine mathematical failure modes:
     - All 40 single-incidence polarity flips of the 10-edge $k=4$ BK gadget fail to cover $\{0,1\}^8$ and are independently rejected by both `dp_a` and `dp_b` (80 mathematical rejections).
     - Across all 255 nonempty subsets $E \subseteq \mathbb{F}_2^3$, replacing odd $j \ge 3$ by even $j = 2$ violates the Section 3.1 energy inequality on 28 subsets (confirming odd $j \ge 3$ is necessary).
     - Restricting Section 7 packing centres from $3Y$ to $Y$ fails to cover $3Y \subseteq Z + 2Y$ on 224 maximal packings (confirming $3Y$ is necessary).
4. **Exact Property & Analytic Constant Stress Suite (`property_stress.py`):**
   - **BK 10-edge $k=4$ gadget:** Exhaustive check across all $2^8 = 256$ assignments (0 uncovered), plus single-edge deletion minimality (4 triple edges uncover 14 assignments each; 6 cyclic edges uncover 28 assignments each).
   - **$3 \times 3$ matrix impossibility & even-$k$ partitions:** Exact `fractions.Fraction` verification of $V C V^{\mathsf{T}} + W D W^{\mathsf{T}} = 0 \implies C = -W D W^{\mathsf{T}}$ across all $2^3 = 8$ diagonal sign matrices $D \in \{\pm 1\}^3$ and all $2^3 = 8$ column orientations of $W$ (64 exact checks, proving $\operatorname{diag}(C)$ never vanishes), exact integer verification of $3^{k/2} < 2^{k-1} + 1$ for all even $k = 6, 8, \dots, 40$, exhaustive verification over all 268 even-part partitions for $k = 6, \dots, 24$, and uniqueness of $(2,2)$ at $k = 4$.
   - **Corollary 8 exact value $\widetilde{m}_2'(2) = 6$:** Exact check of the explicit 6-clause distinct-support 2-CNF witness on 5 variables (0/32 satisfying assignments; deleting any single clause leaves exactly 3 satisfying assignments), plus exhaustive proof that no 5-clause distinct-support 2-CNF on $n \le 5$ variables is unsatisfiable (6 graphs / 6,144 instances at $n=4$; 252 graphs / 258,048 instances at $n=5$) together with the exhaustive 4-clause check on $n = 4$ (15 graphs / 3,840 instances), completing the minimum-degree $\ge 2$ reduction for all variable counts $n$.
   - **Analytic constant stress checks:** Lemma 4 ($M \ge k - 810 D > k - 1300 D$ for $D = 1, \dots, 1000$, max ratio `809.51`; 24 exact `Fraction` $1/4$-bit probability checks; 420 exact binomial Hoeffding tail checks), Lemma 5 (11,955 $(k, M)$ triples across $k = 16, \dots, 4000$ plus exact `Fraction` Chebyshev recurrence cross-checks for $k \le 120$), Section 3.1 ($\log \delta + 10s \ge 3.8487$ for $s = 1, \dots, 500$), and Section 3.4 ($C_1 = 75$ beats $e^{-100s}$ for all $s = 1, \dots, 500$ while $C_1 = 74$ fails the stated upper bound at $s = 1$).

## Integrity Checksums

SHA-256 checksums for the other files in this directory are recorded in `SHA256SUMS.txt`.
