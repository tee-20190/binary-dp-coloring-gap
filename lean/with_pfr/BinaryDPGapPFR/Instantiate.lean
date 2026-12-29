module

public import BinaryDPGap
import PFR.Main

@[expose] public section

/-!
# Discharging `PFRChar2`

The library `BinaryDPGap` proves the cubic bounds from an explicit hypothesis `hPFR : PFRChar2`.
Here that hypothesis is proved from `PFR_conjecture` in the published formalization
`teorth/pfr` (Gowers–Green–Manners–Tao), with exponent `12`, and the cubic theorems are
restated without it.
-/

open scoped Pointwise
open BinaryDPGap

namespace BinaryDPGap.Unconditional

/-- `PFRChar2` holds, with `C_pfr = 12`. -/
theorem pfrChar2 : PFRChar2 := by
  refine ⟨12, ?_⟩
  intro N Y K hY _ hdoub
  have hsum : ((sumset Y Y : Finset (Cube N)) : Set (Cube N)) =
      (Y : Set (Cube N)) + (Y : Set (Cube N)) := by
    ext z
    rw [Finset.mem_coe, mem_sumset, Set.mem_add]
    simp only [Finset.mem_coe]
  have h1 : (((Y : Set (Cube N)) + (Y : Set (Cube N))).ncard : ℝ) ≤
      K * ((Y : Set (Cube N)).ncard : ℝ) := by
    rw [← hsum, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hdoub
  obtain ⟨H, c, hc, _, hcard, hH, hcov⟩ :=
    PFR_conjecture (A := (Y : Set (Cube N))) (K := K) (Finset.coe_nonempty.mpr hY)
      Y.finite_toSet h1
  refine ⟨H, hc.toFinset, ?_, ?_, ?_⟩
  · rw [Set.ncard_coe_finset] at hH
    rw [Fintype.card_eq_nat_card]
    exact hH
  · have h2 : (hc.toFinset.card : ℝ) = (Nat.card c : ℝ) := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card c hc]
    rw [h2]
    exact_mod_cast hcard.le
  · intro y hy
    obtain ⟨t, ht, h, hh, rfl⟩ := Set.mem_add.mp (hcov (Finset.mem_coe.mpr hy))
    refine ⟨t, hc.mem_toFinset.mpr ht, ?_⟩
    rw [add_sub_cancel_left]
    exact hh

/-- **Proposition 3.1**, with no hypothesis. -/
theorem proposition_3_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ {N s : ℕ} (_ : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → spectralNorm f ≤ (s : ℝ) →
      ∃ (ℓ : ℕ) (H : Fin ℓ → Submodule (ZMod 2) (Cube N))
        (z : ∀ i, (Cube N ⧸ H i) → ℤ),
        ℓ ≤ 2 * s ∧
        (∀ x, f x = ∑ i, (z i ((H i).mkQ x) : ℝ)) ∧
        (∀ i, 1 ≤ {c | z i c ≠ 0}.ncard) ∧
        ∑ i, Real.log (2 * ({c | z i c ≠ 0}.ncard : ℝ)) ≤ C * (s : ℝ) ^ 3 :=
  PaperForms.proposition_3_1 pfrChar2

/-- **Theorem 2**, with no hypothesis. -/
theorem theorem2_fourier_cubic_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ {N k s : ℕ} (_ : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → IsPosDef f → SupportedOnBall k f →
      f 0 = (s : ℝ) →
      2 ^ (k - 1) ≤ (topSupport k f).card →
      (k : ℝ) ≤ C * (s : ℝ) ^ 3 :=
  MainTheorems.theorem2_fourier_cubic_gap pfrChar2

/-- **Theorem 1**, with no hypothesis. -/
theorem theorem1_dp_cubic_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m : ℕ}, 2 ≤ k → Even k → CanAntipodalCover k m →
      2 ^ (k - 1) < m ∧ (k : ℝ) ≤ C * ((m - 2 ^ (k - 1) : ℕ) : ℝ) ^ 3 :=
  MainTheorems.theorem1_dp_cubic_gap pfrChar2

/-- **Corollary 8**, cubic rate, with no hypothesis. -/
theorem corollary8_cnf_cubic_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m : ℕ}, 2 ≤ k → CanUnaryCover k m →
      2 ^ k + 2 ≤ m ∧ (k : ℝ) ≤ C * ((m - 2 ^ k : ℕ) : ℝ) ^ 3 :=
  MainTheorems.corollary8_cnf_cubic_gap pfrChar2

/-- `m̃₂(k) ≥ 2^(k-1) + max {2, c k^(1/3)}` for every even `k ≥ 4`, with no hypothesis. -/
theorem mTilde2_cubic_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 4 ≤ k → Even k →
      (2 : ℝ) ^ (k - 1) + max 2 (c * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ (mTilde2 k : ℝ) :=
  Headline.mTilde2_cubic_gap pfrChar2

/-- `m̃₂'(k) ≥ 2^k + max {2, c k^(1/3)}` for every `k ≥ 2`, with no hypothesis. -/
theorem mTilde2Prime_cubic_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
      (2 : ℝ) ^ k + max 2 (c * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ (mTilde2Prime k : ℝ) :=
  Headline.mTilde2Prime_cubic_gap pfrChar2

end BinaryDPGap.Unconditional
