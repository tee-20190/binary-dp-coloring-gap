# The gap above the first-moment bound for binary DP-colouring

**Two questions from Bernshteyn and Kostochka's Problem 1.19 answered.** For every even k ≥ 4, the minimum edge count of a non-2-DP-colourable k-uniform hypergraph with distinct edges exceeds the first-moment bound by at least two; that excess tends to infinity along the even uniformities.**

**Lean 4 proof audit: 33 declarations.** The cube-root rate builds on the published teorth/pfr formalization; the divergence also has an elementary proof. AI systems contributed to the mathematics and formalization. The manuscript awaits independent human review.

Thomas Shanahan · [ORCID 0009-0002-8914-5603](https://orcid.org/0009-0002-8914-5603) · @tee-20190

Archived release [v1.0.0](https://github.com/tee-20190/binary-dp-coloring-gap/releases/tag/v1.0.0) · DOI [10.5281/zenodo.25735674](https://doi.org/10.5281/zenodo.25735674) · commit `4be8a14bfa3fb74abb88c0cce04e6131e1d5af11`

For every even k at least four, every non-2-DP-colourable k-uniform hypergraph with distinct edges has at least 2^(k-1) + max{2, c k^(1/3)} edges, where c > 0 is an absolute constant. In particular the excess over 2^(k-1) tends to infinity along the even uniformities, as Bernshteyn and Kostochka conjectured. The minimum is 10 at k = 4. For k at least two, unsatisfiable Boolean k-CNFs on distinct k-variable supports have at least 2^k + max{2, c k^(1/3)} clauses, and the minimum is 6 at k = 2. These statements are proved in Lean 4. The cube-root rate uses the published formalization teorth/pfr of the polynomial Freiman–Ruzsa theorem in characteristic two. The divergence of the excess also has an elementary proof that avoids that theorem.

[Read the manuscript (PDF)](paper.pdf) · [Markdown version](paper.md) · [LaTeX source](src/paper.tex) · [Verification guide](code/VERIFICATION_README.md) · [Lean statements](lean/Challenge.lean)

## Mathematical scope

An edge carries a matching of forbidden binary words. Two different words on an edge must disagree at every vertex, so an edge forbids at most one word and its complement. A hypergraph is 2-DP-colourable if every such system leaves an allowed assignment. Distinct edges are distinct vertex sets, with arbitrary intersections. In the CNF problem each variable set carries one forbidden word.

Bernshteyn and Kostochka conjectured that the minimum number of edges can exceed 2^(k-1) by an arbitrarily large amount. They ask in [Problem 1.19](https://arxiv.org/abs/1807.08178v4) whether the excess can reach two and whether its limit superior is infinite. The results here answer both questions affirmatively. The excess is at least two for **every even k at least four**, and it tends to infinity along the even uniformities. For odd uniformities the excess vanishes by [Potapov](https://arxiv.org/abs/1905.04461v5) and the singleton case.

## Lean proofs

The formalization uses Lean 4.36.0 and Mathlib v4.36.0. Its audit covers 33 declarations. All of them depend only on `propext`, `Classical.choice` and `Quot.sound`, and the proof libraries contain no `sorry`.

- The library [BinaryDPGap](lean/BinaryDPGap.lean) has 25 audited declarations. Nineteen have no external hypothesis. Six take the polynomial Freiman–Ruzsa theorem in characteristic two as an explicit hypothesis `PFRChar2`.
- The library [BinaryDPGapPFR](lean/with_pfr/BinaryDPGapPFR/Instantiate.lean) proves that hypothesis from `PFR_conjecture` in [teorth/pfr](https://github.com/teorth/pfr) v4.36.0 and restates the six bounds without it. This gives seven more declarations. The eighth entry in its audit is `PFR_conjecture` itself, which is the work of the authors of teorth/pfr. The theorem is due to [Gowers, Green, Manners and Tao](https://arxiv.org/abs/2311.05762).

| Declaration in `BinaryDPGap` | Paper | Content | PFR |
| --- | --- | --- | --- |
| `Headline.mTilde2_divergence` | Theorem 6 | Divergence along even uniformities | not used |
| `Headline.mTilde2_log_gap` | Theorem 6 | Logarithmic bound for the minimum | not used |
| `Unconditional.mTilde2_cubic_gap` | Theorems 1 and 7 | Cube-root bound for the minimum | from teorth/pfr |
| `Unconditional.mTilde2Prime_cubic_gap` | Corollary 8 | Cube-root bound for distinct-support CNFs | from teorth/pfr |
| `MainTheorems.theorem7_exact_k4` | Theorem 7 | Exact minimum at four | not used |
| `MainTheorems.theorem7_dp_excess_ge_two` | Theorem 7 | Excess at least two | not used |
| `MainTheorems.corollary8_exact_k2` | Corollary 8 | Exact minimum for 2-CNFs | not used |
| `MainTheorems.corollary8_cnf_excess_ge_two` | Corollary 8 | CNF excess at least two | not used |
| `Headline.not_colourable_iff` | Section 1 | Matchings and antipodal pairs | not used |
| `Headline.mTilde2_eq` | Section 1 | The minimum in terms of matchings | not used |
| `Headline.mTilde2_mem` | Section 1 | Existence of the DP minimum | not used |
| `Headline.mTilde2Prime_mem` | Section 1 | Existence of the CNF minimum | not used |
| `Unconditional.theorem1_dp_cubic_gap` | Theorem 1 | Cubic inequality for DP-colouring | from teorth/pfr |
| `Unconditional.theorem2_fourier_cubic_gap` | Theorem 2 | Cubic Fourier inequality | from teorth/pfr |
| `Unconditional.corollary8_cnf_cubic_gap` | Corollary 8 | Cubic inequality for CNFs | from teorth/pfr |
| `MainTheorems.theorem6_elementary_fourier_log_gap` | Theorem 6 | Elementary Fourier inequality | not used |
| `MainTheorems.theorem6_elementary_dp_divergence` | Theorem 6 | Divergence for all obstructions | not used |
| `Unconditional.proposition_3_1` | Proposition 3.1 | Grouped decomposition | from teorth/pfr |
| `RigidityAndPositivity.lemma3_extraction` | Lemma 3 | Extraction | not used |
| `PaperForms.lemma4` | Lemma 4 | Rigidity of the top layer | not used |
| `PaperForms.lemma5` | Lemma 5 | Positivity obstruction | not used |
| `SmallExact.bk10_canAntipodalCover` | Section 8 | Ten-edge construction | not used |
| `SmallExact.three_by_three_impossibility` | Section 8 | Sign matrix contradiction | not used |
| `SmallExact.even_k_ge_six_prod_lt` | Section 8 | Even partition bound | not used |
| `SmallExact.cnf6_canUnaryCover` | Section 8 | Six-clause construction | not used |
| `Unconditional.pfrChar2` | Section 3 | Characteristic-two PFR, from teorth/pfr | from teorth/pfr |
| `Headline.mTilde2_cubic_gap` | Theorems 1 and 7 | Conditional cube-root bound | hypothesis |
| `Headline.mTilde2Prime_cubic_gap` | Corollary 8 | Conditional cube-root bound for CNFs | hypothesis |
| `MainTheorems.theorem1_dp_cubic_gap` | Theorem 1 | Conditional cubic inequality | hypothesis |
| `MainTheorems.theorem2_fourier_cubic_gap` | Theorem 2 | Conditional Fourier inequality | hypothesis |
| `MainTheorems.corollary8_cnf_cubic_gap` | Corollary 8 | Conditional cubic inequality for CNFs | hypothesis |
| `PaperForms.proposition_3_1` | Proposition 3.1 | Conditional grouped decomposition | hypothesis |

The formalization does not include the upper bounds of Bernshteyn and Kostochka, Potapov's theorem, the value 3 at k = 2 or explicit values of the constants. The earlier bound of excess at least one for even k was formalized independently in [Open Math Agents](https://github.com/lefttosolve2/open-math-agents), entry arxiv-1807.08178.

### Check the proofs

[Challenge.lean](lean/Challenge.lean) states the 32 declarations above and imports Mathlib alone. Each `sorry` in it is a deliberate hole of that statement file. [Solution.lean](lean/Solution.lean) imports the proofs, and Comparator checks that the two agree. The recorded reports are [axioms.log](lean/axioms.log), [with_pfr/axioms.log](lean/with_pfr/axioms.log) and [kernel_recheck.log](lean/kernel_recheck.log). [SHA256SUMS](lean/SHA256SUMS) lists the files they refer to.

On Linux, install [elan](https://github.com/leanprover/elan) and bubblewrap and run

```sh
cd lean
python3 -B verification/recheck.py
```

The script fetches the Mathlib cache, builds both libraries, compares all 33 axiom reports, replays every module of this package through the Lean kernel, and runs Comparator with two independent kernels. The recorded run used a disposable container that could not create user namespaces, so its Comparator step ran with `--no-sandbox`. The flag removes only the isolation of the build. The result of that step is recorded in [comparator.log](lean/comparator.log).

## Finite checks

The [finite verification suite](code/VERIFICATION_README.md) checks constructions, algebra, small cases and numerical estimates. It needs Python 3.10 or later and only the standard library. Run both modes from the repository root.

```sh
cd code
python -B -S verify_dp.py
python -B -S -O verify_dp.py
```

## Authorship and reuse

AI systems contributed to the mathematics, writing, verification programs and Lean proofs. The manuscript awaits independent human review. The [Lean metadata](lean/formalization.yaml) names the models.

The MIT license covers software and Lean code. Data, tables and documentation use CC BY 4.0. Thomas Shanahan retains all rights to the manuscript in every format. See [LICENSE](LICENSE), [LICENSE-DATA](LICENSE-DATA) and [LICENSE-MANUSCRIPT](LICENSE-MANUSCRIPT).
