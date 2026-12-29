module

public import BinaryDPGap.Definitions
public import BinaryDPGap.Extraction
public import BinaryDPGap.Positivity
public import BinaryDPGap.TopLayer

@[expose] public section

/-!
# Sections 3.5, 4, 5, and 6: Extraction, Rigidity, Positivity Obstruction, and Combiner

Formalizes:
  * `GroupedDecomp`: the grouped coset decomposition `f(x) = ∑_{i=1}^ℓ z_i(x + H_i)`
    and its total logarithmic extraction cost,
  * `lemma3_extraction` (Lemma 3): random linear quotient-map extraction of an affine
    subspace `A = a + H` on which `f` is a nonzero constant with controlled top-layer
    retention,
  * `HasDuplicatePairs` & `lemma4_rigidity` (Lemma 4): the consequence of Hamming-ball
    rigidity needed here, a linear map into `H` doubling weight with `M ≥ k - 1300 D`
    (`PaperForms.lemma4` gives the full parameterization),
  * `lemma5_positivity` (Lemma 5): Chebyshev polynomial positivity obstruction
    `1 ≤ 2 s exp(-√k / 8)`, and
  * `lemma5_k_le_sq_log` & `gap_from_grouped_decomp` (Section 6):
    wiring Lemmas 3, 4, and 5 together into a single clean combiner used by both
    Track A (elementary) and Track B (cubic PFR-conditional).
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.RigidityAndPositivity

/-! ## 1. Grouped coset decomposition interface -/

/-- Summed logarithmic cost `∑_{i=1}^ℓ log(2 L_i)` appearing in Proposition 3.1. -/
noncomputable def totalLogCost {N ℓ : ℕ} {f : Cube N → ℝ}
    (gd : GroupedDecomp N f ℓ) : ℝ :=
  ∑ i : Fin ℓ, Real.log (2 * (gd.L i : ℝ))

theorem one_le_extractionLoss {N ℓ : ℕ} {f : Cube N → ℝ}
    (gd : GroupedDecomp N f ℓ) : 1 ≤ extractionLoss gd := by
  unfold extractionLoss
  have hnonneg : 0 ≤ ∑ i : Fin ℓ,
      (Real.logb 2 ((gd.L i : ℝ) + 1) + (bitBudget (gd.L i) : ℝ) + 1) := by
    apply Finset.sum_nonneg
    intro i _
    have hL : (1 : ℝ) ≤ (gd.L i : ℝ) := by exact_mod_cast gd.L_pos i
    have hlog : 0 ≤ Real.logb 2 ((gd.L i : ℝ) + 1) := by
      apply Real.logb_nonneg (by norm_num) (by linarith)
    have hb : (0 : ℝ) ≤ (bitBudget (gd.L i) : ℝ) := Nat.cast_nonneg _
    linarith
  linarith

/-! ## 2. Lemma 3 (Extraction), Lemma 4 (Rigidity), and Lemma 5 (Positivity) -/

/-- **Lemma 3 (Section 3.5):** Given a grouped representation of `f` and any nonempty
    `T ⊆ {x : f(x) ≠ 0}`, random linear maps on blank coordinates extract an affine
    subspace `A` on which `f` is a nonzero constant with
    `|A ∩ T| ≥ |T| · 2^{-(extractionLoss gd - 1)}`. -/
theorem lemma3_extraction {N ℓ : ℕ} {f : Cube N → ℝ} (gd : GroupedDecomp N f ℓ)
    (T : Finset (Cube N)) (hT_ne : T.Nonempty) (hT_supp : ∀ x ∈ T, f x ≠ 0) :
    ∃ (A : AffineSubspaceF2 N) (c : ℝ),
      c ≠ 0 ∧
      (∀ x : Cube N, memAffine A x → f x = c) ∧
      (T.card : ℝ) * (2 : ℝ) ^ (-(extractionLoss gd - 1)) ≤
        ((affineFinset A ∩ T).card : ℝ) := by
  obtain ⟨P, T', hT', hne, hdiff, hconst, hcard⟩ :=
    Extraction.extract_all Finset.univ gd.H gd.z gd.L gd.L_pos gd.invariant
      gd.support_cosets_le T hT_ne
  obtain ⟨a, ha⟩ := hne
  refine ⟨(a, P), f a, hT_supp a (hT' ha), ?_, ?_⟩
  · intro x hx
    have hx' : x - a ∈ P := hx
    rw [gd.repr x, gd.repr a]
    apply Finset.sum_congr rfl
    intro i _
    have h := hconst i (Finset.mem_univ i) a ha _ hx'
    rw [add_sub_cancel] at h
    rw [h]
  · have hsub : T' ⊆ affineFinset (a, P) ∩ T := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hT' hx⟩
      exact hdiff x hx a ha
    have hle : (T'.card : ℝ) ≤ ((affineFinset (a, P) ∩ T).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans (le_of_eq ?_) (le_trans hcard hle)
    congr 1
    unfold extractionLoss
    rw [add_sub_cancel_left, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num)]
    apply Finset.prod_congr rfl
    intro i _
    have hLpos : (0 : ℝ) < (gd.L i : ℝ) + 1 := by positivity
    rw [Real.rpow_neg (by norm_num), add_assoc, Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hLpos, mul_inv]
    congr 2
    unfold bitBudget
    rw [← Real.rpow_natCast]
    push_cast
    rfl

/-- There is an `M`-bit linear map into `H` with `|L x| ≥ 2 |x|` for every `x`.
    `TopLayer.dup_map` obtains this inequality from disjoint duplicate coordinates.
    The predicate records only the inequality, which is sufficient for Lemma 5. -/
def HasDuplicatePairs {N : ℕ} (H : Submodule (ZMod 2) (Cube N)) (M : ℕ) : Prop :=
  ∃ L : Cube M →ₗ[ZMod 2] Cube N,
    (∀ x : Cube M, L x ∈ H) ∧
    (∀ x : Cube M, 2 * hammingWeight x ≤ hammingWeight (L x))

/-- **Lemma 4 (Section 4):** Any affine subspace `A = a + H ⊆ B_k` containing at least
    `2^(k - D)` points of weight `k` (for `D ≥ 1`) gives a weight-doubling linear map into
    `H` on `M` bits satisfying `k - 1300 D ≤ M ≤ k`. -/
theorem lemma4_rigidity {N k : ℕ} {A : AffineSubspaceF2 N} {D : ℝ}
    (hD : 1 ≤ D)
    (hball : ∀ x : Cube N, memAffine A x → hammingWeight x ≤ k)
    (htop : (2 : ℝ) ^ ((k : ℝ) - D) ≤ ((affineFinset A ∩ topLayer N k).card : ℝ)) :
    ∃ M : ℕ, (k : ℝ) - 1300 * D ≤ (M : ℝ) ∧ M ≤ k ∧ HasDuplicatePairs A.2 M := by
  refine TopLayer.rigidity (a := A.1) (H := A.2) hD ?_ ?_
  · intro h hh
    apply hball
    unfold memAffine
    rwa [add_sub_cancel_left]
  · refine le_trans htop ?_
    have hle : (affineFinset A ∩ topLayer N k).card ≤
        ((HarmonicTools.pts A.2).filter fun h => hammingWeight (A.1 + h) = k).card := by
      apply Finset.card_le_card_of_injOn (fun x => x - A.1)
      · intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hx)
        have h3 : x - A.1 ∈ A.2 := (Finset.mem_filter.mp h1).2
        apply Finset.mem_coe.mpr
        refine Finset.mem_filter.mpr ⟨HarmonicTools.mem_pts.mpr h3, ?_⟩
        rw [add_sub_cancel]
        exact (Finset.mem_filter.mp h2).2
      · intro x _ y _ h
        exact sub_left_injective h
    exact_mod_cast hle

/-- **Lemma 5 (Section 5):** Chebyshev polynomial positivity obstruction on a subspace
    admitting a weight-doubling map on `M ∈ [3k/4, k]` bits (`k ≥ 16`). -/
theorem lemma5_positivity {N k M : ℕ} {f : Cube N → ℝ} {A : AffineSubspaceF2 N} {c : ℝ}
    (hpd : IsPosDef f)
    (hball : SupportedOnBall k f)
    (hconst : ∀ x : Cube N, memAffine A x → f x = c)
    (hc : 1 ≤ |c|)
    (hdup : HasDuplicatePairs A.2 M)
    (hk : 16 ≤ k)
    (hM_lo : 3 * k ≤ 4 * M)
    (hM_hi : M ≤ k) :
    1 ≤ 2 * f 0 * Real.exp (-(Real.sqrt (k : ℝ)) / 8) := by
  obtain ⟨L, hLH, hLw⟩ := hdup
  refine Positivity.positivity_obstruction (a := A.1) (H := A.2) hpd hball ?_ hc L hLH hLw
    hk hM_lo hM_hi
  intro h hh
  apply hconst
  unfold memAffine
  rwa [add_sub_cancel_left]

/-! ## 3. Section 6 combiner: from grouped decomposition to `k` bound (0 `sorry`s!) -/

/-- Elementary algebraic consequence of Lemma 5:
    `1 ≤ 2 s exp(-√k / 8)` with `s ≥ 1` implies `k ≤ 64 (log(2s))²`. -/
theorem lemma5_k_le_sq_log {k : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (hineq : 1 ≤ 2 * s * Real.exp (-(Real.sqrt (k : ℝ)) / 8)) :
    (k : ℝ) ≤ 64 * (Real.log (2 * s)) ^ 2 := by
  have h2s_pos : 0 < 2 * s := by linarith
  have hexp_pos : 0 < Real.exp (Real.sqrt (k : ℝ) / 8) := Real.exp_pos _
  have hmul : Real.exp (Real.sqrt (k : ℝ) / 8) ≤ 2 * s := by
    have h1 := mul_le_mul_of_nonneg_right hineq hexp_pos.le
    rw [one_mul, mul_assoc, ← Real.exp_add] at h1
    have hzero : -(Real.sqrt (k : ℝ)) / 8 + Real.sqrt (k : ℝ) / 8 = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one] at h1
    exact h1
  have hlog : Real.sqrt (k : ℝ) / 8 ≤ Real.log (2 * s) := by
    rw [Real.le_log_iff_exp_le h2s_pos]
    exact hmul
  have hsqrt : Real.sqrt (k : ℝ) ≤ 8 * Real.log (2 * s) := by linarith
  have hsq_nonneg : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (k : ℝ)) ^ 2 ≤ (8 * Real.log (2 * s)) ^ 2 := by
    nlinarith
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [Real.sq_sqrt hk_nonneg] at hsq
  linarith

/-- **Section 6 Master Combiner (0 `sorry`s):**
    Given ANY grouped decomposition `gd` of an integer-valued positive definite function
    `f` supported on `B_k` with `s = f(0) ≥ 1` and `|topSupport k f| ≥ 2^(k-1)`,
    we immediately obtain `k ≤ max (5200 * extractionLoss gd) (64 * (log(2s))²)`. -/
theorem gap_from_grouped_decomp {N k ℓ : ℕ} {f : Cube N → ℝ}
    (hint : IsIntValued f) (hpd : IsPosDef f) (hball : SupportedOnBall k f)
    (hs : 1 ≤ f 0) (htop : 2 ^ (k - 1) ≤ (topSupport k f).card)
    (gd : GroupedDecomp N f ℓ) :
    (k : ℝ) ≤ max (5200 * extractionLoss gd) (64 * (Real.log (2 * f 0)) ^ 2) := by
  set D : ℝ := extractionLoss gd
  have hD : 1 ≤ D := one_le_extractionLoss gd
  by_cases hsmall : (k : ℝ) ≤ 5200 * D
  · exact le_trans hsmall (le_max_left _ _)
  · push_neg at hsmall
    have hk16_real : (16 : ℝ) ≤ (k : ℝ) := by linarith
    have hk16 : 16 ≤ k := by exact_mod_cast hk16_real
    have hT_pos : 0 < (topSupport k f).card := by
      have : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
      omega
    have hT_ne : (topSupport k f).Nonempty := Finset.card_pos.mp hT_pos
    have hT_supp : ∀ x ∈ topSupport k f, f x ≠ 0 := by
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    rcases lemma3_extraction gd (topSupport k f) hT_ne hT_supp with
      ⟨A, c, hc_ne, hconst, hret⟩
    -- Since `c = f(A.1)` is a nonzero integer, `|c| ≥ 1`.
    have hc_ge_one : 1 ≤ |c| := by
      rcases hint A.1 with ⟨n, hn⟩
      have hA1 : memAffine A A.1 := by
        unfold memAffine
        simp
      have hcn : c = (n : ℝ) := by
        rw [← hconst A.1 hA1, hn]
      have hn_ne : n ≠ 0 := by
        intro h0
        apply hc_ne
        rw [hcn, h0, Int.cast_zero]
      have habs_int : (1 : ℤ) ≤ |n| := by
        rcases lt_trichotomy n 0 with hlt | rfl | hgt
        · rw [abs_of_neg hlt]; omega
        · exact (hn_ne rfl).elim
        · rw [abs_of_pos hgt]; omega
      rw [hcn]
      exact_mod_cast habs_int
    -- Since `f` is nonzero on `A` and supported on `B_k`, `A ⊆ B_k`.
    have hA_ball : ∀ x : Cube N, memAffine A x → hammingWeight x ≤ k := by
      intro x hx
      by_contra hgt
      push_neg at hgt
      have hz := hball x hgt
      rw [hconst x hx] at hz
      exact hc_ne hz
    -- Count top-layer points in `A`: `|A ∩ topLayer| ≥ |A ∩ topSupport| ≥ 2^(k - D)`.
    have hA_top : (2 : ℝ) ^ ((k : ℝ) - D) ≤ ((affineFinset A ∩ topLayer N k).card : ℝ) := by
      have hsub : affineFinset A ∩ topSupport k f ⊆ affineFinset A ∩ topLayer N k := by
        intro x hx
        simp only [Finset.mem_inter, topSupport, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      have hcard_le : ((affineFinset A ∩ topSupport k f).card : ℝ) ≤
          ((affineFinset A ∩ topLayer N k).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hT_r : (2 : ℝ) ^ (k - 1) ≤ ((topSupport k f).card : ℝ) := by
        exact_mod_cast htop
      have hpow_pos : 0 < (2 : ℝ) ^ (-(D - 1)) := Real.rpow_pos_of_pos (by norm_num) _
      have hmul : (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(D - 1)) ≤
          ((topSupport k f).card : ℝ) * (2 : ℝ) ^ (-(D - 1)) :=
        mul_le_mul_of_nonneg_right hT_r hpow_pos.le
      have hexp_eq : (2 : ℝ) ^ ((k : ℝ) - D) = (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (-(D - 1)) := by
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [← Real.rpow_natCast (2 : ℝ) (k - 1), hk1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      linarith
    rcases lemma4_rigidity hD hA_ball hA_top with ⟨M, hM_ge, hM_le, hdup⟩
    have hM_lo_real : (3 : ℝ) * (k : ℝ) ≤ 4 * (M : ℝ) := by linarith
    have hM_lo : 3 * k ≤ 4 * M := by exact_mod_cast hM_lo_real
    have hpos_obs := lemma5_positivity hpd hball hconst hc_ge_one hdup hk16 hM_lo hM_le
    have hk_log := lemma5_k_le_sq_log hs hpos_obs
    exact le_trans hk_log (le_max_right _ _)

end BinaryDPGap.RigidityAndPositivity
