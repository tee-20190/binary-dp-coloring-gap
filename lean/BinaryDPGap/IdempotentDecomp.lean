module

public import BinaryDPGap.Definitions
public import BinaryDPGap.RigidityAndPositivity
public import BinaryDPGap.SpanBound
public import BinaryDPGap.Energy
public import BinaryDPGap.BSG
public import BinaryDPGap.MassApprox
public import BinaryDPGap.Tracks

@[expose] public section

/-!
# Sections 3 and 7: Grouped Idempotent Decomposition (Track B PFR & Track A Elementary)

This module splits cleanly into the two parallel decomposition tracks:
  * **Track B (Quantitative cubic cost, conditional on `PFRChar2`):**
    - `section3_1_energy`: short character-product energy lower bound `δ ≥ exp(-10 s)`,
    - `section3_2_dense_translate_pfr`: Balog–Szemerédi–Gowers + `hPFR : PFRChar2`,
    - `section3_3_linear_mass_approx`: uniform `L^p` coset approximation charging
      codimension **linearly** to captured spectral mass (`codim_V U ≤ C p s ‖u_U‖_A`),
      building on Sanders (`arXiv:1804.04050`, Proposition 2.3),
    - `proposition_3_1_grouped_decomp`: Section 3.4 outer iteration summing logarithmic
      costs via `∑ m_i ≤ s` to obtain `extractionLoss gd ≤ C * s^3`.
  * **Track A (100% PFR-free elementary track — ZERO external conjectures):**
    - `petridis_minimal_growth`: Petridis's minimal-growth inequality `|4Y| ≤ K^4 |Y|`,
    - `ruzsa_3Y_span_bound`: Ruzsa maximal packing in `3Y` giving
      `|span(Y)| ≤ 2^(K^4) * K * |Y|`,
    - `elementary_grouped_decomp`: Section 7 outer iteration with `p = exp(C₂ s)`
      giving `extractionLoss gd ≤ exp(C * s)`.

Zero custom `axiom`s, zero `native_decide`, zero `admit`.
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.IdempotentDecomp

open BinaryDPGap.RigidityAndPositivity

/-! ## 1. Track B: Section 3 grouped decomposition (conditional on `PFRChar2`) -/

/-- Normalized additive energy `δ = |E|^{-3} |{(a,b,c,d) ∈ E^4 : a + b = c + d}|`. -/
noncomputable def additiveEnergy {N : ℕ} (E : Finset (Cube N)) : ℝ :=
  ((E.card : ℝ) ^ 3)⁻¹ *
    ((Finset.univ.filter fun q : Cube N × Cube N × Cube N × Cube N =>
      q.1 ∈ E ∧ q.2.1 ∈ E ∧ q.2.2.1 ∈ E ∧ q.2.2.2 ∈ E ∧
      q.1 + q.2.1 = q.2.2.1 + q.2.2.2).card : ℝ)

/-- **Section 3.1:** Short character product `P(γ) = ∏ (1 + i λ ε_j (-1)^{γ · X_j})`
    forces additive energy `δ ≥ exp(-10 s)` on the rounded support `E = supp u_ℤ`. -/
theorem section3_1_energy {N s : ℕ} (hs : 1 ≤ s) (u : Cube N → ℝ) (uZ : Cube N → ℤ)
    (hnorm : spectralNorm u ≤ (s : ℝ))
    (hclose : ∀ x : Cube N, |u x - (uZ x : ℝ)| ≤ Real.exp (-100 * (s : ℝ)))
    (E : Finset (Cube N)) (hE : ∀ x, x ∈ E ↔ uZ x ≠ 0) (hE_ne : E.Nonempty) :
    Real.exp (-10 * (s : ℝ)) ≤ additiveEnergy E := by
  have h := Energy.energy_bound hs u uZ hnorm hclose E hE hE_ne
  have hn : (0 : ℝ) < (E.card : ℝ) ^ 3 := by
    have : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE_ne
    positivity
  unfold additiveEnergy
  rw [Energy.card_quad, inv_mul_eq_div, le_div_iff₀ hn]
  exact h

/-- **Section 3.2 (Track B):** Balog–Szemerédi–Gowers + `hPFR : PFRChar2` extracts a
    subspace `V` and translate `a + V` with `|V| ≥ exp(-C s) |E|` and relative density
    `|E ∩ (a + V)| / |V| ≥ exp(-C s)`. -/
theorem section3_2_dense_translate_pfr (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N s : ℕ} (hs : 1 ≤ s) (E : Finset (Cube N)),
      E.Nonempty → Real.exp (-10 * (s : ℝ)) ≤ additiveEnergy E →
      ∃ (V : Submodule (ZMod 2) (Cube N)) (a : Cube N),
        Real.exp (-C * (s : ℝ)) * (E.card : ℝ) ≤ (Fintype.card V : ℝ) ∧
        Real.exp (-C * (s : ℝ)) * (Fintype.card V : ℝ) ≤
          ((E.filter fun x => x - a ∈ V).card : ℝ) := by
  obtain ⟨C, hC, hD⟩ := Tracks.dense_pfr hPFR
  refine ⟨C, hC, ?_⟩
  intro N s hs E hne hen
  have hn : (0 : ℝ) < (E.card : ℝ) ^ 3 := by
    have : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    positivity
  unfold additiveEnergy at hen
  rw [Energy.card_quad, inv_mul_eq_div, le_div_iff₀ hn] at hen
  obtain ⟨V, a, h1, h2⟩ := hD hs E hne hen
  refine ⟨V, a, ?_, ?_⟩
  · rw [HarmonicTools.card_eq_pts]; exact h1
  · rw [HarmonicTools.card_eq_pts]; exact h2

/-- **Section 3.3 (Linear charge to captured spectral mass):**
    Adapting Sanders (`arXiv:1804.04050`, Prop. 2.3), charges codimension linearly to
    captured spectral mass `M(t)` via Chang's moment bound `l ≤ 2p / t²`, giving
    `codim_V U ≤ C p s ‖u_U‖_A` with uniform `L^p` error `≤ 1/16` on every coset. -/
theorem section3_3_linear_mass_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ {N s : ℕ} (p : ℝ) (hp : 2 ≤ p) (hs : 1 ≤ s)
      (V : Submodule (ZMod 2) (Cube N)) (u : Cube N → ℝ),
      spectralNorm u ≤ (s : ℝ) →
      ∃ U : Submodule (ZMod 2) (Cube N),
        U ≤ V ∧
        ((Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) U : ℕ) : ℝ) ≤
          C * p * (s : ℝ) * spectralNorm (cosetAvg U u) ∧
        ∀ a : Cube N,
          (((Fintype.card U : ℝ))⁻¹ *
            ∑ w : U, |u (a + w.1) - cosetAvg U u (a + w.1)| ^ p) ^ (1 / p) ≤ 1 / 16 := by
  refine ⟨1024, by norm_num, ?_⟩
  intro N s p hp hs V u hu
  obtain ⟨U, hUV, hcod, hgood⟩ := MassApprox.mass_approx hp hs u hu V
  refine ⟨U, hUV, ?_, ?_⟩
  · rw [Nat.cast_sub (Submodule.finrank_mono hUV)]
    linarith
  · intro a
    rw [HarmonicTools.card_eq_pts,
      HarmonicTools.sum_eq_pts U (fun w => |u (a + w) - cosetAvg U u (a + w)| ^ p)]
    exact hgood a

/-- **Proposition 3.1 (Track B, conditional on `PFRChar2`):**
    Outer iteration with `p = C₁ s` sums the logarithmic costs via `∑ m_i ≤ s`,
    producing a `GroupedDecomp` with `ℓ ≤ 2s` and `extractionLoss gd ≤ C * s^3`. -/
theorem proposition_3_1_grouped_decomp (hPFR : PFRChar2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N s : ℕ} (hs : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → spectralNorm f ≤ (s : ℝ) →
      ∃ (ℓ : ℕ) (gd : GroupedDecomp N f ℓ),
        ℓ ≤ 2 * s ∧
        totalLogCost gd ≤ C * (s : ℝ) ^ 3 ∧
        extractionLoss gd ≤ C * (s : ℝ) ^ 3 :=
  Tracks.decomp_pfr hPFR

/-! ## 2. Track A: Section 7 elementary Petridis–Ruzsa decomposition (PFR-free!) -/

/-- **Section 7 (Petridis minimal-growth step):**
    If `Y ⊆ F₂^N` is nonempty with `|Y + Y| ≤ K |Y|`, then `|4 Y| ≤ K^4 |Y|`. -/
theorem petridis_minimal_growth {N K : ℕ} (hK : 1 ≤ K) (Y : Finset (Cube N))
    (hY : Y.Nonempty) (hdoub : (sumset Y Y).card ≤ K * Y.card) :
    (sumset (sumset Y Y) (sumset Y Y)).card ≤ K ^ 4 * Y.card :=
  SpanBound.petridis Y hY hdoub

/-- **Section 7 (Ruzsa `3Y` covering & span bound):**
    A maximal disjoint family of translates `z + Y` with `z ∈ 3Y` satisfies `|Z| ≤ K^4`,
    `3Y ⊆ Z + 2Y`, and `span(Y) ⊆ span(Z) + 2Y`, hence `|span(Y)| ≤ 2^(K^4) * K * |Y|`. -/
theorem ruzsa_3Y_span_bound {N K : ℕ} (hK : 1 ≤ K) (Y : Finset (Cube N))
    (hY : Y.Nonempty) (hdoub : (sumset Y Y).card ≤ K * Y.card) :
    Fintype.card (Submodule.span (ZMod 2) (Y : Set (Cube N))) ≤
      2 ^ (K ^ 4) * K * Y.card := by
  rw [HarmonicTools.card_eq_pts]
  exact SpanBound.span_bound Y hY hdoub

/-- **Section 7 (Track A, 100% PFR-free grouped decomposition):**
    Using `ruzsa_3Y_span_bound` in place of `[GGMT]` and `p = exp(C₂ s)` in Sections
    3.3–3.4 produces a `GroupedDecomp` with `extractionLoss gd ≤ exp(C * s)`. -/
theorem elementary_grouped_decomp :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N s : ℕ} (hs : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → spectralNorm f ≤ (s : ℝ) →
      ∃ (ℓ : ℕ) (gd : GroupedDecomp N f ℓ),
        ℓ ≤ 2 * s ∧
        extractionLoss gd ≤ Real.exp (C * (s : ℝ)) :=
  Tracks.decomp_elementary

end BinaryDPGap.IdempotentDecomp
