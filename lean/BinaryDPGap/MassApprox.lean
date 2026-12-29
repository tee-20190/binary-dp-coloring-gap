module

public import BinaryDPGap.HarmonicTools

@[expose] public section

/-!
# Section 3.3: uniform `L^p` approximation with a linear charge to captured spectral mass

The layer-cake integral of the paper is replaced by an induction on the smallest value, and
the even-moment expansion by the exact moment generating function; both give the same shape
of bound with explicit constants.
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.MassApprox

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools BinaryDPGap.FourierReduction

variable {N : ℕ}

/-- If every threshold captures little mass then the total pairing is small. -/
lemma threshold (m b : Cube N → ℝ) (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, 0 ≤ b i) {κ : ℝ}
    (S : Finset (Cube N)) :
    (∀ i ∈ S, b i ^ 2 * ∑ j ∈ S.filter (fun j => b i ≤ b j), m j ≤ κ) →
    ∑ i ∈ S, m i * b i ≤ 2 * Real.sqrt κ * Real.sqrt (∑ i ∈ S, m i) := by
  refine Finset.induction_on_min_value b S ?_ ?_
  · intro _; simp
  · intro a s ha hmin ih hyp
    have h1 : ∀ i ∈ s, b i ^ 2 * ∑ j ∈ s.filter (fun j => b i ≤ b j), m j ≤ κ := by
      intro i hi
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        (hyp i (Finset.mem_insert_of_mem hi))
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_insert _ _)) fun j _ _ => hm j
    have h2 := ih h1
    have h3 := hyp a (Finset.mem_insert_self _ _)
    have h4 : (insert a s).filter (fun j => b a ≤ b j) = insert a s := by
      apply Finset.filter_true_of_mem
      intro j hj
      rcases Finset.mem_insert.mp hj with h | hj
      · rw [h]
      · exact hmin j hj
    rw [h4, Finset.sum_insert ha] at h3
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    set M := ∑ i ∈ s, m i with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => hm i
    have hX2 : Real.sqrt (m a + M) ^ 2 = m a + M := Real.sq_sqrt (add_nonneg (hm a) hM0)
    have hY2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0
    have hYX : Real.sqrt M ≤ Real.sqrt (m a + M) := Real.sqrt_le_sqrt (by linarith [hm a])
    set X := Real.sqrt (m a + M)
    set Y := Real.sqrt M
    have h5 : b a * X ≤ Real.sqrt κ := by
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      rw [mul_pow, hX2]; exact h3
    have h6 : m a = X ^ 2 - Y ^ 2 := by rw [hX2, hY2]; ring
    rw [h6]
    nlinarith [mul_nonneg (sub_nonneg.mpr hYX) (sub_nonneg.mpr h5),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hYX) (sub_nonneg.mpr hYX)) (hb a)]

lemma rpow_le_exp {x p μ : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hμ : 0 < μ) :
    x ^ p ≤ (p / μ) ^ p * Real.exp (μ * x - p) := by
  have h1 : μ * x / p ≤ Real.exp (μ * x / p - 1) := by
    have := Real.add_one_le_exp (μ * x / p - 1); linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 hp.le
  rw [← Real.exp_mul] at h2
  have e1 : (μ * x / p - 1) * p = μ * x - p := by field_simp
  have e2 : x ^ p = (p / μ) ^ p * (μ * x / p) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  rw [e1] at h2
  rw [e2]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `L^p` norm of a signed sum of independent characters. -/
lemma lp_bound (W : Submodule (ZMod 2) (Cube N)) (Λ : Finset (Cube N)) (hΛ : Indep W Λ)
    (β : Cube N → ℝ) (hβ : ∀ γ, β γ = 1 ∨ β γ = -1) {p : ℝ} (hp : 2 ≤ p) (hl : 1 ≤ Λ.card) :
    ∑ w ∈ pts W, |∑ γ ∈ Λ, β γ * chi w γ| ^ p ≤
      ((pts W).card : ℝ) * (Real.sqrt (p * Λ.card)) ^ p := by
  have hp0 : 0 < p := by linarith
  have hl' : (1 : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast hl
  set l : ℝ := (Λ.card : ℝ) with hldef
  have hpl : 0 < p * l := by positivity
  have hR2 : Real.sqrt (p * l) ^ 2 = p * l := Real.sq_sqrt hpl.le
  have hR0 : 0 < Real.sqrt (p * l) := Real.sqrt_pos.mpr hpl
  set R := Real.sqrt (p * l) with hR
  set μ : ℝ := p / R with hμ
  have hμ0 : 0 < μ := by positivity
  have hpμ : p / μ = R := by rw [hμ]; field_simp
  have hμ2 : l * (μ ^ 2 / 2) = p / 2 := by
    rw [hμ, div_pow, hR2]; field_simp
  have hRp : 0 < R ^ p := Real.rpow_pos_of_pos hR0 p
  have h1 : ∀ w ∈ pts W, |∑ γ ∈ Λ, β γ * chi w γ| ^ p ≤
      R ^ p * Real.exp (-p) * (Real.exp (μ * ∑ γ ∈ Λ, β γ * chi w γ) +
        Real.exp (μ * ∑ γ ∈ Λ, -β γ * chi w γ)) := by
    intro w _
    have hneg : ∑ γ ∈ Λ, -β γ * chi w γ = -∑ γ ∈ Λ, β γ * chi w γ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro γ _; ring
    rw [hneg]
    set Z := ∑ γ ∈ Λ, β γ * chi w γ
    have h2 := rpow_le_exp (abs_nonneg Z) hp0 hμ0
    rw [hpμ] at h2
    refine le_trans h2 ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hRp.le
    have h3 : Real.exp (μ * |Z| - p) = Real.exp (-p) * Real.exp (μ * |Z|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases abs_cases Z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (μ * -Z)]
    · linarith [Real.exp_pos (μ * Z)]
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mgf W μ β hβ Λ hΛ,
    mgf W μ (fun γ => -β γ) (fun γ => by
      rcases hβ γ with h | h
      · right; simp only [h]
      · left; simp only [h, neg_neg]) Λ hΛ]
  have hm0 := pts_card_pos W
  set m : ℝ := ((pts W).card : ℝ)
  have h4 : Real.cosh μ ^ Λ.card ≤ Real.exp (p / 2) := by
    calc Real.cosh μ ^ Λ.card ≤ (Real.exp (μ ^ 2 / 2)) ^ Λ.card :=
          pow_le_pow_left₀ (Real.cosh_pos μ).le (Real.cosh_le_exp_half_sq _) _
      _ = Real.exp (p / 2) := by rw [← Real.exp_nat_mul, ← hldef, hμ2]
  have h5 : Real.exp (-p) * (2 * Real.exp (p / 2)) ≤ 1 := by
    have h6 : 2 ≤ Real.exp (p / 2) := by
      have := Real.add_one_le_exp (p / 2); linarith
    have h7 : Real.exp (-p) * (Real.exp (p / 2) * Real.exp (p / 2)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : -p + (p / 2 + p / 2) = 0 := by ring
      rw [this, Real.exp_zero]
    have h8 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (p / 2)).le
    have h9 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (-p)).le
    linarith
  calc R ^ p * Real.exp (-p) * (m * Real.cosh μ ^ Λ.card + m * Real.cosh μ ^ Λ.card)
      = m * R ^ p * (Real.exp (-p) * (2 * Real.cosh μ ^ Λ.card)) := by ring
    _ ≤ m * R ^ p * (Real.exp (-p) * (2 * Real.exp (p / 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith
    _ ≤ m * R ^ p * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = m * R ^ p := mul_one _

/-- Explicit finite-dimensional `L^p` duality. -/
lemma exists_dual {ι : Type*} (s : Finset ι) (g : ι → ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ h : ι → ℝ, ∑ i ∈ s, g i * h i = (∑ i ∈ s, |g i| ^ p) ^ (1 / p) ∧
      ∀ Z : ι → ℝ, ∑ i ∈ s, Z i * h i ≤ (∑ i ∈ s, |Z i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hnn : ∀ Z : ι → ℝ, 0 ≤ ∑ i ∈ s, |Z i| ^ p := fun Z =>
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  set A : ℝ := ∑ i ∈ s, |g i| ^ p with hA
  rcases (hnn g).eq_or_lt with h0 | hApos
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [← hA] at h0
      rw [← h0, Real.zero_rpow (by positivity)]; simp
    · intro Z
      simp only [mul_zero, Finset.sum_const_zero]
      exact Real.rpow_nonneg (hnn Z) _
  rw [← hA] at hApos
  set q : ℝ := p / (p - 1) with hq
  have hq0 : 0 < q := by positivity
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    rw [hq, inv_div]; field_simp; ring
  have hqinv : -(1 / q) + 1 = 1 / p := by
    rw [hq]; field_simp; ring
  refine ⟨fun i => A ^ (-(1 / q)) * ((if 0 ≤ g i then 1 else -1) * |g i| ^ (p - 1)), ?_, ?_⟩
  · have h1 : ∀ i ∈ s, g i * (A ^ (-(1 / q)) * ((if 0 ≤ g i then 1 else -1) * |g i| ^ (p - 1))) =
        A ^ (-(1 / q)) * |g i| ^ p := by
      intro i _
      have h2 : g i * (if 0 ≤ g i then (1 : ℝ) else -1) = |g i| := by
        split_ifs with h
        · rw [abs_of_nonneg h, mul_one]
        · rw [abs_of_neg (not_le.mp h)]; ring
      have h3 : |g i| * |g i| ^ (p - 1) = |g i| ^ p := by
        by_cases h : g i = 0
        · rw [h, abs_zero, zero_mul, Real.zero_rpow hp0.ne']
        · have h' : |g i| ≠ 0 := abs_ne_zero.mpr h
          rw [Real.rpow_sub_one h']; field_simp
      calc g i * (A ^ (-(1 / q)) * ((if 0 ≤ g i then 1 else -1) * |g i| ^ (p - 1)))
          = A ^ (-(1 / q)) * ((g i * (if 0 ≤ g i then (1 : ℝ) else -1)) * |g i| ^ (p - 1)) := by
            ring
        _ = _ := by rw [h2, h3]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← hA, ← Real.rpow_add_one hApos.ne', hqinv]
  · intro Z
    refine le_trans (Real.inner_le_Lp_mul_Lq s Z _ hpq) ?_
    apply mul_le_of_le_one_right (Real.rpow_nonneg (hnn Z) _)
    have h1 : ∑ i ∈ s, |A ^ (-(1 / q)) * ((if 0 ≤ g i then 1 else -1) * |g i| ^ (p - 1))| ^ q =
        1 := by
      have h2 : ∀ i ∈ s,
          |A ^ (-(1 / q)) * ((if 0 ≤ g i then 1 else -1) * |g i| ^ (p - 1))| ^ q =
          A⁻¹ * |g i| ^ p := by
        intro i _
        have e1 : |(if 0 ≤ g i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
        have e2 : 0 ≤ A ^ (-(1 / q)) := Real.rpow_nonneg hApos.le _
        have e3 : 0 ≤ |g i| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg _) _
        rw [abs_mul, abs_mul, e1, one_mul, abs_of_nonneg e2, abs_of_nonneg e3,
          Real.mul_rpow e2 e3, ← Real.rpow_mul hApos.le, ← Real.rpow_mul (abs_nonneg _)]
        have e4 : -(1 / q) * q = -1 := by field_simp
        have e5 : (p - 1) * q = p := by rw [hq]; field_simp
        rw [e4, e5, Real.rpow_neg_one]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← hA]
      exact inv_mul_cancel₀ hApos.ne'
    rw [h1, Real.one_rpow]

/-- One refinement step of Section 3.3. -/
lemma refine_step {p : ℝ} (hp : 2 ≤ p) {s : ℕ} (hs : 1 ≤ s) (u : Cube N → ℝ)
    (hu : spectralNorm u ≤ (s : ℝ)) (W : Submodule (ZMod 2) (Cube N)) (a : Cube N)
    (hbad : 1 / 16 < (((pts W).card : ℝ)⁻¹ *
      ∑ w ∈ pts W, |u (a + w) - cosetAvg W u (a + w)| ^ p) ^ (1 / p)) :
    ∃ W' < W, (Module.finrank (ZMod 2) W : ℝ) ≤ Module.finrank (ZMod 2) W' +
      1024 * p * s * (spectralNorm (cosetAvg W' u) - spectralNorm (cosetAvg W u)) := by
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hp0 : 0 < p := by linarith
  have hm0 := pts_card_pos W
  set m : ℝ := ((pts W).card : ℝ) with hm
  let g : Cube N → ℝ := fun w => u (a + w) - cosetAvg W u (a + w)
  obtain ⟨h, hh1, hh2⟩ := exists_dual (pts W) g (by linarith : 1 < p)
  have hscale : ∀ B : ℝ, 0 ≤ B → B ^ (1 / p) = m ^ (1 / p) * (m⁻¹ * B) ^ (1 / p) := by
    intro B hB
    rw [← Real.mul_rpow hm0.le (by positivity), ← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
  have hc0 : 0 < m ^ (1 / p) := Real.rpow_pos_of_pos hm0 _
  set c : ℝ := m ^ (1 / p) with hc
  have hG : c * (1 / 16) < ∑ w ∈ pts W, g w * h w := by
    rw [hh1, hscale _ (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_lt_mul_of_pos_left hbad hc0
  let S : Finset (Cube N) := Finset.univ \ perp W
  let H : Cube N → ℝ := fun γ => ∑ w ∈ pts W, h w * chi w γ
  have hg : ∀ w, g w = ∑ γ ∈ S, fourier u γ * chi (a + w) γ := by
    intro w
    change u (a + w) - cosetAvg W u (a + w) = _
    rw [cosetAvg_eq_sum]
    have h1 := Finset.sum_sdiff (f := fun γ => fourier u γ * chi (a + w) γ)
      (Finset.subset_univ (perp W))
    rw [fourier_inversion u (a + w)] at h1
    linarith
  have hpair : ∑ w ∈ pts W, g w * h w ≤ ∑ γ ∈ S, |fourier u γ| * |H γ| := by
    have h1 : ∑ w ∈ pts W, g w * h w = ∑ γ ∈ S, fourier u γ * chi a γ * H γ := by
      calc ∑ w ∈ pts W, g w * h w
          = ∑ w ∈ pts W, ∑ γ ∈ S, fourier u γ * chi a γ * (h w * chi w γ) := by
            apply Finset.sum_congr rfl
            intro w _
            rw [hg, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro γ _
            rw [chi_add_left]; ring
        _ = _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro γ _
            rw [← Finset.mul_sum]
    rw [h1]
    apply Finset.sum_le_sum
    intro γ _
    refine le_trans (le_abs_self _) (le_of_eq ?_)
    rw [abs_mul, abs_mul, chi_abs, mul_one]
  let b : Cube N → ℝ := fun γ => |H γ| / c
  have hb0 : ∀ γ, 0 ≤ b γ := fun γ => div_nonneg (abs_nonneg _) hc0.le
  have hbH : ∀ γ, |H γ| = c * b γ := by
    intro γ
    change |H γ| = c * (|H γ| / c)
    rw [div_eq_mul_inv, mul_comm |H γ|, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  have hsum : 1 / 16 < ∑ γ ∈ S, |fourier u γ| * b γ := by
    have h1 : ∑ γ ∈ S, |fourier u γ| * |H γ| = c * ∑ γ ∈ S, |fourier u γ| * b γ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro γ _
      rw [hbH]; ring
    rw [h1] at hpair
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hG hpair) hc0.le
  -- a good threshold
  set κ : ℝ := 1 / (1024 * s) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨γ0, hγ0, ht⟩ : ∃ γ0 ∈ S, κ < b γ0 ^ 2 *
      ∑ γ ∈ S.filter (fun γ => b γ0 ≤ b γ), |fourier u γ| := by
    by_contra hno
    push_neg at hno
    have h1 := threshold (fun γ => |fourier u γ|) b (fun _ => abs_nonneg _) hb0 S hno
    have h2 : ∑ γ ∈ S, |fourier u γ| ≤ s := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => abs_nonneg _) hu
    have h3 : Real.sqrt κ * Real.sqrt (∑ γ ∈ S, |fourier u γ|) ≤ 1 / 32 := by
      calc Real.sqrt κ * Real.sqrt (∑ γ ∈ S, |fourier u γ|)
          ≤ Real.sqrt κ * Real.sqrt s :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
        _ = Real.sqrt (κ * s) := (Real.sqrt_mul hκ0.le _).symm
        _ = Real.sqrt ((1 / 32) ^ 2) := by congr 1; rw [hκ]; field_simp; norm_num
        _ = 1 / 32 := Real.sqrt_sq (by norm_num)
    linarith
  set t : ℝ := b γ0 with htdef
  set St : Finset (Cube N) := S.filter (fun γ => t ≤ b γ) with hSt
  set Mt : ℝ := ∑ γ ∈ St, |fourier u γ| with hMt
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht0 : 0 ≤ t := hb0 γ0
  obtain ⟨Λ, hΛS, hΛi, hΛm⟩ := exists_indep W St
  -- the moment bound
  have hl : (Λ.card : ℝ) * t ^ 2 ≤ p := by
    rcases Nat.eq_zero_or_pos Λ.card with h0 | hpos
    · rw [h0]; simp; exact hp0.le
    let β : Cube N → ℝ := fun γ => if 0 ≤ H γ then 1 else -1
    have hβ : ∀ γ, β γ = 1 ∨ β γ = -1 := by
      intro γ; simp only [β]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hβH : ∀ γ, β γ * H γ = |H γ| := by
      intro γ; simp only [β]; split_ifs with h'
      · rw [abs_of_nonneg h', one_mul]
      · rw [abs_of_neg (not_le.mp h')]; ring
    have hlr : (0 : ℝ) < (Λ.card : ℝ) := by exact_mod_cast hpos
    set l : ℝ := (Λ.card : ℝ) with hldef
    have h1 : l * (c * t) ≤ ∑ w ∈ pts W, (∑ γ ∈ Λ, β γ * chi w γ) * h w := by
      have h2 : ∑ w ∈ pts W, (∑ γ ∈ Λ, β γ * chi w γ) * h w = ∑ γ ∈ Λ, |H γ| := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro γ _
        rw [← hβH]
        change _ = β γ * ∑ w ∈ pts W, h w * chi w γ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _; ring
      rw [h2]
      calc l * (c * t) = ∑ _γ ∈ Λ, c * t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ γ ∈ Λ, |H γ| := by
            apply Finset.sum_le_sum
            intro γ hγ
            rw [hbH]
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp (hΛS hγ)).2 hc0.le
    have h3 := le_trans h1 (hh2 fun w => ∑ γ ∈ Λ, β γ * chi w γ)
    have h4 := lp_bound W Λ hΛi β hβ hp hpos
    rw [← hldef, ← hm] at h4
    have hR0 : 0 ≤ Real.sqrt (p * l) := Real.sqrt_nonneg _
    have h5 : (∑ w ∈ pts W, |∑ γ ∈ Λ, β γ * chi w γ| ^ p) ^ (1 / p) ≤
        c * Real.sqrt (p * l) := by
      refine le_trans (Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) h4 (by positivity)) ?_
      rw [Real.mul_rpow hm0.le (Real.rpow_nonneg hR0 _), ← Real.rpow_mul hR0,
        mul_one_div_cancel hp0.ne', Real.rpow_one]
    have h6 : c * (l * t) ≤ c * Real.sqrt (p * l) := by
      calc c * (l * t) = l * (c * t) := by ring
        _ ≤ _ := le_trans h3 h5
    have h7 := le_of_mul_le_mul_left h6 hc0
    have h8 : (l * t) ^ 2 ≤ p * l := by
      calc (l * t) ^ 2 ≤ (Real.sqrt (p * l)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hlr.le ht0) h7 2
        _ = p * l := Real.sq_sqrt (mul_pos hp0 hlr).le
    have h9 : l * (l * t ^ 2) ≤ l * p := by
      calc l * (l * t ^ 2) = (l * t) ^ 2 := by ring
        _ ≤ p * l := h8
        _ = l * p := mul_comm _ _
    exact le_of_mul_le_mul_left h9 hlr
  have hγ0St : γ0 ∈ St := Finset.mem_filter.mpr ⟨hγ0, le_refl _⟩
  refine ⟨cut W St, lt_of_le_of_ne (cut_le W St) ?_, ?_⟩
  · intro heq
    apply (Finset.mem_sdiff.mp hγ0).2
    rw [mem_perp]
    intro w hw
    rw [← heq] at hw
    exact (mem_cut.mp hw).2 γ0 hγ0St
  · have h1 : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (cut W St) + Λ.card := by
      refine le_trans (finrank_le_cut W Λ) (Nat.add_le_add_right ?_ _)
      apply Submodule.finrank_mono
      intro w hw
      exact mem_cut.mpr ⟨(mem_cut.mp hw).1, hΛm w (mem_cut.mp hw).1 (mem_cut.mp hw).2⟩
    have h2 : Mt ≤ spectralNorm (cosetAvg (cut W St) u) - spectralNorm (cosetAvg W u) := by
      rw [spectralNorm_cosetAvg, spectralNorm_cosetAvg]
      have hdisj : Disjoint (perp W) St := by
        rw [Finset.disjoint_left]
        intro γ hγ hγ'
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ').1).2 hγ
      have hsub : perp W ∪ St ⊆ perp (cut W St) := by
        intro γ hγ
        rcases Finset.mem_union.mp hγ with hγ | hγ
        · exact perp_anti (cut_le W St) hγ
        · rw [mem_perp]
          intro w hw
          exact (mem_cut.mp hw).2 γ hγ
      have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun γ => |fourier u γ|) hsub
        fun _ _ _ => abs_nonneg _
      rw [Finset.sum_union hdisj] at h3
      linarith
    have h3 : (Λ.card : ℝ) ≤ 1024 * p * s * Mt := by
      have h4 : 1 ≤ 1024 * s * (t ^ 2 * Mt) := by
        have h5 : κ * (1024 * s) = 1 := by rw [hκ]; field_simp
        have h6 := mul_le_mul_of_nonneg_right ht.le (by positivity : (0 : ℝ) ≤ 1024 * s)
        rw [h5] at h6
        linarith
      have hl0 : (0 : ℝ) ≤ (Λ.card : ℝ) := Nat.cast_nonneg _
      calc (Λ.card : ℝ) = Λ.card * 1 := (mul_one _).symm
        _ ≤ Λ.card * (1024 * s * (t ^ 2 * Mt)) := mul_le_mul_of_nonneg_left h4 hl0
        _ = (Λ.card * t ^ 2) * (1024 * s * Mt) := by ring
        _ ≤ p * (1024 * s * Mt) := mul_le_mul_of_nonneg_right hl (by positivity)
        _ = 1024 * p * s * Mt := by ring
    have h4 : (Module.finrank (ZMod 2) W : ℝ) ≤
        Module.finrank (ZMod 2) (cut W St) + Λ.card := by exact_mod_cast h1
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1024 * p * s)
    linarith

/-- **Section 3.3.** -/
theorem mass_approx {p : ℝ} (hp : 2 ≤ p) {s : ℕ} (hs : 1 ≤ s) (u : Cube N → ℝ)
    (hu : spectralNorm u ≤ (s : ℝ)) (V : Submodule (ZMod 2) (Cube N)) :
    ∃ U ≤ V, (Module.finrank (ZMod 2) V : ℝ) ≤ Module.finrank (ZMod 2) U +
        1024 * p * s * spectralNorm (cosetAvg U u) ∧
      ∀ a : Cube N, (((pts U).card : ℝ)⁻¹ *
        ∑ w ∈ pts U, |u (a + w) - cosetAvg U u (a + w)| ^ p) ^ (1 / p) ≤ 1 / 16 := by
  have key : ∀ (d : ℕ) (W : Submodule (ZMod 2) (Cube N)), Module.finrank (ZMod 2) W ≤ d →
      ∃ U ≤ W, (Module.finrank (ZMod 2) W : ℝ) ≤ Module.finrank (ZMod 2) U +
          1024 * p * s * (spectralNorm (cosetAvg U u) - spectralNorm (cosetAvg W u)) ∧
        ∀ a : Cube N, (((pts U).card : ℝ)⁻¹ *
          ∑ w ∈ pts U, |u (a + w) - cosetAvg U u (a + w)| ^ p) ^ (1 / p) ≤ 1 / 16 := by
    intro d
    induction d with
    | zero =>
      intro W hW
      by_cases hgood : ∀ a : Cube N, (((pts W).card : ℝ)⁻¹ *
          ∑ w ∈ pts W, |u (a + w) - cosetAvg W u (a + w)| ^ p) ^ (1 / p) ≤ 1 / 16
      · exact ⟨W, le_refl _, by simp, hgood⟩
      · push_neg at hgood
        obtain ⟨a, ha⟩ := hgood
        obtain ⟨W', hlt, _⟩ := refine_step hp hs u hu W a ha
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
    | succ d ih =>
      intro W hW
      by_cases hgood : ∀ a : Cube N, (((pts W).card : ℝ)⁻¹ *
          ∑ w ∈ pts W, |u (a + w) - cosetAvg W u (a + w)| ^ p) ^ (1 / p) ≤ 1 / 16
      · exact ⟨W, le_refl _, by simp, hgood⟩
      · push_neg at hgood
        obtain ⟨a, ha⟩ := hgood
        obtain ⟨W', hlt, hW'⟩ := refine_step hp hs u hu W a ha
        have hf := Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨U, hU, hUc, hUg⟩ := ih W' (by omega)
        refine ⟨U, le_trans hU hlt.le, ?_, hUg⟩
        have e : 1024 * p * s * (spectralNorm (cosetAvg U u) - spectralNorm (cosetAvg W u)) =
            1024 * p * s * (spectralNorm (cosetAvg U u) - spectralNorm (cosetAvg W' u)) +
            1024 * p * s * (spectralNorm (cosetAvg W' u) - spectralNorm (cosetAvg W u)) := by ring
        rw [e]; linarith
  obtain ⟨U, hU, hUc, hUg⟩ := key _ V (le_refl _)
  refine ⟨U, hU, ?_, hUg⟩
  have h1 : 0 ≤ 1024 * p * s * spectralNorm (cosetAvg V u) :=
    mul_nonneg (by positivity) (spectralNorm_nonneg _)
  rw [mul_sub] at hUc
  linarith

end BinaryDPGap.MassApprox
