module

public import BinaryDPGap.HarmonicTools

@[expose] public section

/-!
# Lemma 5 (Section 5): the Chebyshev positivity obstruction
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.Positivity

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools BinaryDPGap.FourierReduction

variable {M : ℕ}

lemma dot_bit (w : Cube M) (i : Fin M) : dotMod2 w (bit i) = w i := by
  simp [dotMod2, bit]

lemma weight_real (z : Cube M) :
    (hammingWeight z : ℝ) = ∑ i, (1 - chi z (bit i)) / 2 := by
  unfold hammingWeight
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [chi_bit]
  rcases zmod2_cases (z i) with h | h
  · rw [h, sgn_zero]; simp
  · rw [h, sgn_one]; norm_num

lemma weight_le_add_bit (v : Cube M) (i : Fin M) :
    hammingWeight v ≤ hammingWeight (v + bit i) + 1 := by
  rw [← card_supp, ← card_supp]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le i _)
  intro j hj
  rw [Finset.mem_insert]
  by_cases h : j = i
  · exact Or.inl h
  · right
    rw [mem_supp, Pi.add_apply, bit_ne h, add_zero]
    exact mem_supp.mp hj

lemma weight_add_ones (x : Cube M) :
    hammingWeight x + hammingWeight (x + (fun _ => 1 : Cube M)) = M := by
  unfold hammingWeight
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      ((if x i ≠ 0 then 1 else 0) + if (x + (fun _ => 1 : Cube M)) i ≠ 0 then 1 else 0) = 1 := by
    intro i _
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases (x i) with hx | hx <;> simp [hx, h11]
  rw [Finset.sum_congr rfl h]
  simp

/-- `z ↦ |z|^d` has no Fourier mass above level `d`. -/
lemma low_degree_pow (d : ℕ) : ∀ v : Cube M, d < hammingWeight v →
    ∑ z : Cube M, chi v z * (hammingWeight z : ℝ) ^ d = 0 := by
  induction d with
  | zero =>
    intro v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [hammingWeight_zero] at hv
      omega
    simp only [pow_zero, mul_one]
    have h := sum_chi_eq v
    rw [if_neg hv0] at h
    rw [← h]
    exact Finset.sum_congr rfl fun z _ => chi_comm v z
  | succ d ih =>
    intro v hv
    have h1 : ∀ z : Cube M, chi v z * (hammingWeight z : ℝ) ^ (d + 1) =
        ∑ i, (1 / 2) * (chi v z * (hammingWeight z : ℝ) ^ d -
          chi (v + bit i) z * (hammingWeight z : ℝ) ^ d) := by
      intro z
      have h2 : ∀ i, (1 / 2) * (chi v z * (hammingWeight z : ℝ) ^ d -
          chi (v + bit i) z * (hammingWeight z : ℝ) ^ d) =
          chi v z * (hammingWeight z : ℝ) ^ d * ((1 - chi z (bit i)) / 2) := by
        intro i
        rw [chi_add_left, chi_comm (bit i) z]; ring
      rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, ← weight_real, pow_succ]
      ring
    rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ih v (by omega), ih (v + bit i), sub_zero,
      mul_zero]
    have := weight_le_add_bit v i
    omega

lemma low_degree (P : Polynomial ℝ) (v : Cube M) (hv : P.natDegree < hammingWeight v) :
    ∑ z : Cube M, chi v z * P.eval (hammingWeight z : ℝ) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have h1 : ∀ z : Cube M, chi v z * (P.coeff j * (hammingWeight z : ℝ) ^ j) =
      P.coeff j * (chi v z * (hammingWeight z : ℝ) ^ j) := fun z => by ring
  rw [Finset.sum_congr rfl fun z _ => h1 z, ← Finset.mul_sum, low_degree_pow, mul_zero]
  have := Finset.mem_range.mp hj
  omega

/-- Growth of the Chebyshev polynomial just outside `[-1, 1]`. -/
lemma chebyshev_growth {M d : ℕ} (hM : 2 ≤ M) :
    Real.exp ((d : ℝ) * (1 / Real.sqrt M)) / 2 ≤
      (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (((M : ℝ) + 1) / ((M : ℝ) - 1)) := by
  have hM' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  set x0 : ℝ := ((M : ℝ) + 1) / ((M : ℝ) - 1) with hx0
  have hx1 : 1 ≤ x0 := by rw [hx0, le_div_iff₀ hM1]; linarith
  have hs : (0 : ℝ) < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
  have hcosh : Real.cosh (1 / Real.sqrt M) ≤ x0 := by
    refine le_trans (Real.cosh_le_exp_half_sq _) ?_
    have hsq : (1 / Real.sqrt (M : ℝ)) ^ 2 / 2 = 1 / (2 * M) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      field_simp
    rw [hsq]
    set y : ℝ := 1 / (2 * (M : ℝ)) with hy
    have hyM : y * (2 * (M : ℝ)) = 1 := by rw [hy]; field_simp
    have h1 : 1 - y ≤ Real.exp (-y) := Real.one_sub_le_exp_neg y
    have hE : 0 < Real.exp y := Real.exp_pos y
    have h2 : Real.exp y * (1 - y) ≤ 1 := by
      calc Real.exp y * (1 - y) ≤ Real.exp y * Real.exp (-y) :=
            mul_le_mul_of_nonneg_left h1 hE.le
        _ = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp y * (2 * (M : ℝ) - 1) ≤ 2 * M := by
      have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 2 * M)
      have h5 : Real.exp y * (1 - y) * (2 * M) = Real.exp y * (2 * M - y * (2 * M)) := by ring
      rw [h5, hyM] at h4
      linarith
    rw [hx0, le_div_iff₀ hM1]
    have h6 : (0 : ℝ) < 2 * M - 1 := by linarith
    have h7 : Real.exp y ≤ 2 * M / (2 * M - 1) := by rwa [le_div_iff₀ h6]
    refine le_trans (mul_le_mul_of_nonneg_right h7 hM1.le) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ h6]
    nlinarith
  have hθ := Real.cosh_arcosh hx1
  have hθ0 := Real.arcosh_nonneg hx1
  set θ := Real.arcosh x0
  have hle : 1 / Real.sqrt M ≤ θ := by
    rw [← hθ] at hcosh
    have := Real.cosh_le_cosh.mp hcosh
    rwa [abs_of_pos (by positivity), abs_of_nonneg hθ0] at this
  rw [← hθ, Polynomial.Chebyshev.T_real_cosh, Real.cosh_eq]
  have h1 : Real.exp ((d : ℝ) * (1 / Real.sqrt M)) ≤ Real.exp (((d : ℤ) : ℝ) * θ) := by
    apply Real.exp_le_exp.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)
  have h2 := Real.exp_pos (-(((d : ℤ) : ℝ) * θ))
  linarith

theorem positivity_obstruction {N k M : ℕ} {f : Cube N → ℝ} {a : Cube N}
    {H : Submodule (ZMod 2) (Cube N)} {c : ℝ}
    (hpd : IsPosDef f) (hball : SupportedOnBall k f)
    (hconst : ∀ h ∈ H, f (a + h) = c) (hc : 1 ≤ |c|)
    (L : Cube M →ₗ[ZMod 2] Cube N) (hLH : ∀ x, L x ∈ H)
    (hLw : ∀ x, 2 * hammingWeight x ≤ hammingWeight (L x))
    (hk : 16 ≤ k) (hM_lo : 3 * k ≤ 4 * M) (hM_hi : M ≤ k) :
    1 ≤ 2 * f 0 * Real.exp (-(Real.sqrt (k : ℝ)) / 8) := by
  -- pushforward of the Fourier masses
  let Lt : Cube N → Cube M := fun y m => dotMod2 (L (bit m)) y
  have hLt : ∀ x y, dotMod2 (L x) y = dotMod2 x (Lt y) := by
    intro x y
    have h1 : dotL y (L x) = ∑ m, x m * dotL y (L (bit m)) := by
      conv_lhs => rw [cube_eq_sum_bit x]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [map_smul, map_smul, smul_eq_mul]
    exact h1
  let W : Cube M → ℝ := fun z => ∑ y : Cube N, if Lt y = z then fourier f y else 0
  have hW0 : ∀ z, 0 ≤ W z := by
    intro z
    apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact hpd y
    · exact le_refl _
  have hg : (fun x : Cube M => f (L x)) = fun x => ∑ z : Cube M, W z * chi x z := by
    funext x
    rw [← fourier_inversion f (L x)]
    simp only [W, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (Lt y)]
    · rw [if_pos rfl]
      unfold chi
      rw [hLt]
    · intro z _ hz
      rw [if_neg (Ne.symm hz), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hWf : ∀ z, W z = (2 : ℝ)⁻¹ ^ M * ∑ x : Cube M, f (L x) * chi x z := by
    intro z
    have h := fourier_char_sum W z
    rw [← hg] at h
    exact h.symm
  have hWsum : ∑ z, W z = f 0 := by
    have h := congr_fun hg 0
    simp only [map_zero, chi_zero_left, mul_one] at h
    exact h.symm
  have hW1 : 1 ≤ W 0 := by
    have h1 : cosetAvg H f a = c := by
      rw [cosetAvg_eq_pts, Finset.sum_congr rfl fun w hw => hconst w (mem_pts.mp hw)]
      have := pts_card_pos H
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ this.ne', one_mul]
    rw [cosetAvg_eq_sum] at h1
    have h2 : |c| ≤ ∑ y ∈ perp H, fourier f y := by
      rw [← h1]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, chi_abs, mul_one, abs_of_nonneg (hpd y)]
    have h3 : ∑ y ∈ perp H, fourier f y ≤ W 0 := by
      calc ∑ y ∈ perp H, fourier f y
          = ∑ y ∈ perp H, if Lt y = 0 then fourier f y else 0 := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [if_pos]
            funext m
            exact mem_perp.mp hy _ (hLH _)
        _ ≤ W 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro y _ _
            split_ifs
            · exact hpd y
            · exact le_refl _
    linarith
  -- the test polynomial
  have hM12 : 12 ≤ M := by omega
  have hM12r : (12 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM12
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  set d : ℕ := M - k / 2 - 1 with hd
  let Q : Polynomial ℝ := (Polynomial.Chebyshev.T ℝ (d : ℤ)).comp
    (Polynomial.C (((M : ℝ) + 1) / ((M : ℝ) - 1)) -
      Polynomial.C (2 / ((M : ℝ) - 1)) * Polynomial.X)
  have hQdeg : Q.natDegree ≤ d := by
    have h1 : (Polynomial.C (((M : ℝ) + 1) / ((M : ℝ) - 1)) -
      Polynomial.C (2 / ((M : ℝ) - 1)) * Polynomial.X).natDegree ≤ 1 := by
      compute_degree
    simp only [Q]
    rw [Polynomial.natDegree_comp, Polynomial.Chebyshev.natDegree_T]
    calc (d : ℤ).natAbs * _ ≤ (d : ℤ).natAbs * 1 := Nat.mul_le_mul_left _ h1
      _ = d := by simp
  have hQeval : ∀ t : ℝ, Q.eval t = (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval
      (((M : ℝ) + 1) / ((M : ℝ) - 1) - 2 / ((M : ℝ) - 1) * t) := by
    intro t
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  let one : Cube M := fun _ => 1
  have hzero : ∑ z : Cube M, W z * (chi one z * Q.eval (hammingWeight z : ℝ)) = 0 := by
    have h1 : ∀ z : Cube M, W z * (chi one z * Q.eval (hammingWeight z : ℝ)) =
        ∑ x : Cube M, (2 : ℝ)⁻¹ ^ M * f (L x) *
          (chi (x + one) z * Q.eval (hammingWeight z : ℝ)) := by
      intro z
      rw [hWf z, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [chi_add_left]; ring
    rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x _
    rw [← Finset.mul_sum]
    by_cases hx : k < hammingWeight (L x)
    · rw [hball _ hx]; ring
    · rw [low_degree Q (x + one), mul_zero]
      have h2 := weight_add_ones x
      have h3 := hLw x
      have h4 : hammingWeight (x + one) = hammingWeight (x + (fun _ => 1 : Cube M)) := rfl
      omega
  have hbound : W 0 * Q.eval 0 ≤ f 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Cube M))] at hzero hWsum
    rw [chi_zero_right, hammingWeight_zero, Nat.cast_zero, one_mul] at hzero
    have h1 : -(∑ z ∈ Finset.univ.erase (0 : Cube M),
        W z * (chi one z * Q.eval (hammingWeight z : ℝ))) ≤
        ∑ z ∈ Finset.univ.erase (0 : Cube M), W z := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro z hz
      have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz
      have hw1 : 1 ≤ hammingWeight z := by
        rw [← card_supp]
        apply Finset.card_pos.mpr
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hz0
        apply supp_injective
        rw [hne]
        ext i; simp [mem_supp]
      have hwM : hammingWeight z ≤ M := by
        have := weight_add_ones z; omega
      have hw1' : (1 : ℝ) ≤ (hammingWeight z : ℝ) := by exact_mod_cast hw1
      have hwM' : (hammingWeight z : ℝ) ≤ (M : ℝ) := by exact_mod_cast hwM
      have hQ1 : |Q.eval (hammingWeight z : ℝ)| ≤ 1 := by
        rw [hQeval]
        apply Polynomial.Chebyshev.abs_eval_T_real_le_one
        have he : ((M : ℝ) + 1) / ((M : ℝ) - 1) - 2 / ((M : ℝ) - 1) * (hammingWeight z : ℝ) =
            ((M : ℝ) + 1 - 2 * (hammingWeight z : ℝ)) / ((M : ℝ) - 1) := by
          field_simp
        rw [he, abs_le]
        constructor
        · rw [le_div_iff₀ hM1]; linarith
        · rw [div_le_iff₀ hM1]; linarith
      have hprod : |chi one z * Q.eval (hammingWeight z : ℝ)| ≤ 1 := by
        rw [abs_mul, chi_abs, one_mul]; exact hQ1
      have h2 := (abs_le.mp hprod).1
      nlinarith [hW0 z]
    have h3 := hW0 0
    linarith
  have hgrow : Real.exp (Real.sqrt k / 8) / 2 ≤ Q.eval 0 := by
    rw [hQeval, mul_zero, sub_zero]
    refine le_trans ?_ (chebyshev_growth (d := d) (by omega : 2 ≤ M))
    have hexp : Real.sqrt k / 8 ≤ (d : ℝ) * (1 / Real.sqrt M) := by
      have hsM : (0 : ℝ) < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
      rw [mul_one_div, le_div_iff₀ hsM]
      have h1 : Real.sqrt (M : ℝ) ≤ Real.sqrt k :=
        Real.sqrt_le_sqrt (by exact_mod_cast hM_hi)
      have h2 : Real.sqrt (k : ℝ) * Real.sqrt k = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
      have h3 : (k : ℝ) ≤ 8 * (d : ℝ) := by
        have : k ≤ 8 * d := by omega
        exact_mod_cast this
      have h4 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (k : ℝ))
      linarith
    have := Real.exp_le_exp.mpr hexp
    linarith
  -- conclusion
  have hE : 0 < Real.exp (Real.sqrt k / 8) := Real.exp_pos _
  have hfin : Real.exp (Real.sqrt k / 8) / 2 ≤ f 0 := by
    have h1 : 0 ≤ Q.eval 0 := by linarith
    nlinarith
  have hneg : Real.exp (-(Real.sqrt (k : ℝ)) / 8) = (Real.exp (Real.sqrt k / 8))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hE]
  linarith

end BinaryDPGap.Positivity
