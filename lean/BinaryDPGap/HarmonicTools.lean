module

public import BinaryDPGap.CubeTools
public import BinaryDPGap.FourierReduction

@[expose] public section

/-!
# Harmonic analysis relative to a linear subspace

Annihilators, orthogonality on subspaces, coset averages on the Fourier side, independent
families of functionals on a subspace, and their exact moment generating function.
All statements are proved; they support Sections 3, 4 and 5.
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.HarmonicTools

open BinaryDPGap.CubeTools BinaryDPGap.FourierReduction

variable {N : ℕ}

lemma chi_eq_one_iff {x y : Cube N} : chi x y = 1 ↔ dotMod2 x y = 0 := by
  unfold chi
  by_cases h : dotMod2 x y = 0
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro h1; norm_num at h1
    · intro h1; exact absurd h1 h

lemma chi_eq_neg_one {x y : Cube N} (h : dotMod2 x y ≠ 0) : chi x y = -1 := by
  unfold chi; exact if_neg h

/-- The functional `x ↦ x · y`. -/
def dotL (y : Cube N) : Cube N →ₗ[ZMod 2] ZMod 2 where
  toFun x := dotMod2 x y
  map_add' a b := dotMod2_add_left a b y
  map_smul' c x := by
    simp only [dotMod2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

lemma dotL_apply (y x : Cube N) : dotL y x = dotMod2 x y := rfl

lemma cube_eq_sum_bit (x : Cube N) : x = ∑ i, x i • (bit i : Cube N) := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [bit_self]
  · intro i _ hij
    simp [bit_ne (Ne.symm hij)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Points and annihilator of a subspace -/

/-- The points of a subspace as a `Finset`. -/
noncomputable def pts (H : Submodule (ZMod 2) (Cube N)) : Finset (Cube N) :=
  Finset.univ.filter fun x => x ∈ H

/-- The annihilator `H^⊥` as a `Finset`. -/
noncomputable def perp (H : Submodule (ZMod 2) (Cube N)) : Finset (Cube N) :=
  Finset.univ.filter fun y => ∀ h ∈ H, dotMod2 h y = 0

lemma mem_pts {H : Submodule (ZMod 2) (Cube N)} {x : Cube N} : x ∈ pts H ↔ x ∈ H := by
  simp [pts]

lemma mem_perp {H : Submodule (ZMod 2) (Cube N)} {y : Cube N} :
    y ∈ perp H ↔ ∀ h ∈ H, dotMod2 h y = 0 := by
  simp [perp]

lemma pts_card_pos (H : Submodule (ZMod 2) (Cube N)) : (0 : ℝ) < ((pts H).card : ℝ) := by
  have : (pts H).Nonempty := ⟨0, mem_pts.mpr H.zero_mem⟩
  exact_mod_cast Finset.card_pos.mpr this

lemma perp_card_pos (H : Submodule (ZMod 2) (Cube N)) : (0 : ℝ) < ((perp H).card : ℝ) := by
  have : (perp H).Nonempty := ⟨0, mem_perp.mpr fun h _ => dotMod2_zero_right h⟩
  exact_mod_cast Finset.card_pos.mpr this

lemma perp_add {H : Submodule (ZMod 2) (Cube N)} {y z : Cube N} (hy : y ∈ perp H)
    (hz : z ∈ perp H) : y + z ∈ perp H := by
  rw [mem_perp] at hy hz ⊢
  intro h hh
  rw [dotMod2_add_right, hy h hh, hz h hh, add_zero]

lemma perp_anti {U W : Submodule (ZMod 2) (Cube N)} (h : U ≤ W) : perp W ⊆ perp U := by
  intro y hy
  rw [mem_perp] at hy ⊢
  exact fun x hx => hy x (h hx)

lemma card_eq_pts (H : Submodule (ZMod 2) (Cube N)) [Fintype H] :
    Fintype.card H = (pts H).card :=
  Fintype.card_of_subtype (pts H) (fun _ => mem_pts)

lemma sum_eq_pts (H : Submodule (ZMod 2) (Cube N)) [Fintype H] (g : Cube N → ℝ) :
    ∑ w : H, g w.1 = ∑ w ∈ pts H, g w :=
  (Finset.sum_subtype (pts H) (fun _ => mem_pts) g).symm

/-- Every point outside `H` is separated from `H` by a character trivial on `H`. -/
lemma exists_perp {H : Submodule (ZMod 2) (Cube N)} {v : Cube N} (hv : v ∉ H) :
    ∃ y ∈ perp H, dotMod2 v y = 1 := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hv
  let y : Cube N := fun i => f (bit i)
  have hfy : ∀ x, f x = dotMod2 x y := by
    intro x
    conv_lhs => rw [cube_eq_sum_bit x]
    rw [map_sum]
    simp only [dotMod2, map_smul, smul_eq_mul, y]
  refine ⟨y, mem_perp.mpr ?_, ?_⟩
  · intro h hh
    rw [← hfy]
    exact LinearMap.mem_ker.mp (hle hh)
  · rw [← hfy]
    exact (zmod2_cases _).resolve_left hf

lemma add_add_self (x y : Cube N) : x + y + y = x := by
  rw [add_assoc, cube_add_self, add_zero]

lemma sum_perp_chi (H : Submodule (ZMod 2) (Cube N)) (v : Cube N) :
    ∑ y ∈ perp H, chi v y = if v ∈ H then ((perp H).card : ℝ) else 0 := by
  by_cases hv : v ∈ H
  · rw [if_pos hv, Finset.sum_congr rfl (fun y hy => chi_eq_one_iff.mpr (mem_perp.mp hy v hv))]
    simp
  · rw [if_neg hv]
    obtain ⟨y0, hy0, h1⟩ := exists_perp hv
    have hm : chi v y0 = -1 := chi_eq_neg_one (by rw [h1]; exact one_ne_zero)
    have hneg : ∑ y ∈ perp H, chi v y = ∑ y ∈ perp H, -chi v y := by
      apply Finset.sum_nbij' (fun y => y + y0) (fun y => y + y0)
      · intro y hy; exact perp_add hy hy0
      · intro y hy; exact perp_add hy hy0
      · intro y _; exact add_add_self y y0
      · intro y _; exact add_add_self y y0
      · intro y _
        rw [chi_add_right, hm]; ring
    rw [Finset.sum_neg_distrib] at hneg
    linarith

lemma sum_pts_chi (H : Submodule (ZMod 2) (Cube N)) (y : Cube N) :
    ∑ x ∈ pts H, chi x y = if y ∈ perp H then ((pts H).card : ℝ) else 0 := by
  by_cases hy : y ∈ perp H
  · rw [if_pos hy, Finset.sum_congr rfl
      (fun x hx => chi_eq_one_iff.mpr (mem_perp.mp hy x (mem_pts.mp hx)))]
    simp
  · rw [if_neg hy]
    rw [mem_perp] at hy
    push_neg at hy
    obtain ⟨h, hh, h1⟩ := hy
    have hm : chi h y = -1 := chi_eq_neg_one h1
    have hneg : ∑ x ∈ pts H, chi x y = ∑ x ∈ pts H, -chi x y := by
      apply Finset.sum_nbij' (fun x => x + h) (fun x => x + h)
      · intro x hx; exact mem_pts.mpr (H.add_mem (mem_pts.mp hx) hh)
      · intro x hx; exact mem_pts.mpr (H.add_mem (mem_pts.mp hx) hh)
      · intro x _; exact add_add_self x h
      · intro x _; exact add_add_self x h
      · intro x _
        rw [chi_add_left, hm]; ring
    rw [Finset.sum_neg_distrib] at hneg
    linarith

/-! ## Coset averages on the Fourier side -/

lemma cosetAvg_eq_pts (U : Submodule (ZMod 2) (Cube N)) (u : Cube N → ℝ) (x : Cube N) :
    cosetAvg U u x = ((pts U).card : ℝ)⁻¹ * ∑ w ∈ pts U, u (x + w) := by
  unfold cosetAvg
  rw [card_eq_pts, sum_eq_pts U (fun w => u (x + w))]

lemma cosetAvg_eq_sum (U : Submodule (ZMod 2) (Cube N)) (u : Cube N → ℝ) (x : Cube N) :
    cosetAvg U u x = ∑ γ ∈ perp U, fourier u γ * chi x γ := by
  have hpos := pts_card_pos U
  have h1 : ∑ w ∈ pts U, u (x + w) =
      ∑ γ : Cube N, fourier u γ * chi x γ * ∑ w ∈ pts U, chi w γ := by
    calc ∑ w ∈ pts U, u (x + w)
        = ∑ w ∈ pts U, ∑ γ : Cube N, fourier u γ * chi x γ * chi w γ := by
          apply Finset.sum_congr rfl
          intro w _
          rw [← fourier_inversion u (x + w)]
          apply Finset.sum_congr rfl
          intro γ _
          rw [chi_add_left]; ring
      _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro γ _
          rw [Finset.mul_sum]
  rw [cosetAvg_eq_pts, h1, Finset.mul_sum]
  have h2 : perp U = Finset.univ.filter (fun γ => γ ∈ perp U) := by ext; simp
  conv_rhs => rw [h2, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro γ _
  rw [sum_pts_chi]
  by_cases h : γ ∈ perp U
  · rw [if_pos h, if_pos h, mul_comm (fourier u γ * chi x γ), ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]
  · rw [if_neg h, if_neg h]; ring

lemma fourier_char_sum (c : Cube N → ℝ) (y : Cube N) :
    fourier (fun x => ∑ γ : Cube N, c γ * chi x γ) y = c y := by
  unfold fourier
  have h1 : ∑ x : Cube N, (∑ γ : Cube N, c γ * chi x γ) * chi x y =
      ∑ γ : Cube N, c γ * ∑ x : Cube N, chi x (γ + y) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro γ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [chi_add_right]; ring
  rw [h1, Finset.sum_eq_single y]
  · rw [cube_add_self, sum_chi_eq, if_pos rfl]
    have hpow : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination c y * hpow
  · intro γ _ hγ
    rw [sum_chi_eq, if_neg, mul_zero]
    intro h
    apply hγ
    have := congrArg (· + y) h
    simpa [add_assoc, cube_add_self] using this
  · intro h; exact absurd (Finset.mem_univ _) h

lemma fourier_cosetAvg (U : Submodule (ZMod 2) (Cube N)) (u : Cube N → ℝ) (y : Cube N) :
    fourier (cosetAvg U u) y = if y ∈ perp U then fourier u y else 0 := by
  have h : cosetAvg U u =
      fun x => ∑ γ : Cube N, (if γ ∈ perp U then fourier u γ else 0) * chi x γ := by
    funext x
    rw [cosetAvg_eq_sum]
    have h2 : perp U = Finset.univ.filter (fun γ => γ ∈ perp U) := by ext; simp
    conv_lhs => rw [h2, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro γ _
    by_cases h : γ ∈ perp U
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [h, fourier_char_sum]

lemma spectralNorm_cosetAvg (U : Submodule (ZMod 2) (Cube N)) (u : Cube N → ℝ) :
    spectralNorm (cosetAvg U u) = ∑ γ ∈ perp U, |fourier u γ| := by
  unfold spectralNorm
  have h2 : perp U = Finset.univ.filter (fun γ => γ ∈ perp U) := by ext; simp
  conv_rhs => rw [h2, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro γ _
  rw [fourier_cosetAvg]
  by_cases h : γ ∈ perp U
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, abs_zero]

lemma fourier_sub (u v : Cube N → ℝ) (y : Cube N) :
    fourier (fun x => u x - v x) y = fourier u y - fourier v y := by
  unfold fourier
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _; ring

lemma spectralNorm_sub_cosetAvg (U : Submodule (ZMod 2) (Cube N)) (u : Cube N → ℝ) :
    spectralNorm (fun x => u x - cosetAvg U u x) =
      spectralNorm u - spectralNorm (cosetAvg U u) := by
  unfold spectralNorm
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  rw [fourier_sub, fourier_cosetAvg]
  by_cases h : γ ∈ perp U
  · rw [if_pos h]; simp
  · rw [if_neg h]; simp

lemma spectralNorm_nonneg (u : Cube N → ℝ) : 0 ≤ spectralNorm u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_le_spectralNorm (u : Cube N → ℝ) (x : Cube N) : |u x| ≤ spectralNorm u := by
  rw [← fourier_inversion u x]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  unfold spectralNorm
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro y _
  rw [abs_mul, chi_abs, mul_one]

lemma cosetAvg_add {U : Submodule (ZMod 2) (Cube N)} (u : Cube N → ℝ) (x : Cube N)
    {h : Cube N} (hh : h ∈ U) : cosetAvg U u (x + h) = cosetAvg U u x := by
  rw [cosetAvg_eq_sum, cosetAvg_eq_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [chi_add_left, chi_eq_one_iff.mpr (mem_perp.mp hγ h hh), mul_one]

/-! ## Independent functionals on a subspace -/

/-- The functionals in `Λ` can be prescribed arbitrarily on `W`. -/
def Indep (W : Submodule (ZMod 2) (Cube N)) (Λ : Finset (Cube N)) : Prop :=
  ∀ g : Cube N → ZMod 2, ∃ w ∈ W, ∀ γ ∈ Λ, dotMod2 w γ = g γ

lemma Indep.subset {W : Submodule (ZMod 2) (Cube N)} {Λ Λ' : Finset (Cube N)}
    (h : Indep W Λ) (hs : Λ' ⊆ Λ) : Indep W Λ' := by
  intro g
  obtain ⟨w, hw, h1⟩ := h g
  exact ⟨w, hw, fun γ hγ => h1 γ (hs hγ)⟩

/-- A maximal independent subfamily controls the whole family. -/
lemma exists_indep (W : Submodule (ZMod 2) (Cube N)) (S : Finset (Cube N)) :
    ∃ Λ ⊆ S, Indep W Λ ∧
      ∀ w ∈ W, (∀ γ ∈ Λ, dotMod2 w γ = 0) → ∀ γ ∈ S, dotMod2 w γ = 0 := by
  have hne : (S.powerset.filter (Indep W)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    intro g
    exact ⟨0, W.zero_mem, by simp⟩
  obtain ⟨Λ, hΛ, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hΛ
  refine ⟨Λ, hΛ.1, hΛ.2, ?_⟩
  intro w hw hz γ hγ
  by_contra hne0
  have h1 : dotMod2 w γ = 1 := (zmod2_cases _).resolve_left hne0
  have hγΛ : γ ∉ Λ := fun h => hne0 (hz γ h)
  have hQ' : Indep W (insert γ Λ) := by
    intro g
    obtain ⟨w', hw', hag⟩ := hΛ.2 g
    refine ⟨w' + (g γ - dotMod2 w' γ) • w, W.add_mem hw' (W.smul_mem _ hw), ?_⟩
    intro i hi
    have hsm : dotMod2 ((g γ - dotMod2 w' γ) • w) i = (g γ - dotMod2 w' γ) * dotMod2 w i :=
      (dotL i).map_smul _ _
    rw [dotMod2_add_left, hsm]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [h1]; ring
    · rw [hz i hi, hag i hi]; ring
  have hle := hmax (insert γ Λ) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hγ hΛ.1), hQ'⟩)
  rw [Finset.card_insert_of_notMem hγΛ] at hle
  omega

/-- Exact exponential moment of a signed sum of independent characters. -/
lemma mgf (W : Submodule (ZMod 2) (Cube N)) (μ : ℝ) (β : Cube N → ℝ)
    (hβ : ∀ γ, β γ = 1 ∨ β γ = -1) (Λ : Finset (Cube N)) (hΛ : Indep W Λ) :
    ∑ w ∈ pts W, Real.exp (μ * ∑ γ ∈ Λ, β γ * chi w γ) =
      ((pts W).card : ℝ) * Real.cosh μ ^ Λ.card := by
  induction Λ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : Indep W s := hΛ.subset (Finset.subset_insert _ _)
    obtain ⟨w0, hw0, h0⟩ := hΛ (fun γ => if γ = a then 1 else 0)
    have ha1 : chi w0 a = -1 := by
      apply chi_eq_neg_one
      rw [h0 a (Finset.mem_insert_self _ _), if_pos rfl]
      exact one_ne_zero
    have hs1 : ∀ γ ∈ s, chi w0 γ = 1 := by
      intro γ hγ
      apply chi_eq_one_iff.mpr
      rw [h0 γ (Finset.mem_insert_of_mem hγ), if_neg]
      rintro rfl; exact ha hγ
    set F : Cube N → ℝ := fun w => Real.exp (μ * ∑ γ ∈ s, β γ * chi w γ) with hF
    have e1 : ∑ w ∈ pts W, Real.exp (μ * ∑ γ ∈ insert a s, β γ * chi w γ) =
        ∑ w ∈ pts W, F w * Real.exp (μ * (β a * chi w a)) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_insert ha, mul_add, Real.exp_add, mul_comm]
    have e2 : ∑ w ∈ pts W, F w * Real.exp (μ * (β a * chi w a)) =
        ∑ w ∈ pts W, F w * Real.exp (-(μ * (β a * chi w a))) := by
      apply Finset.sum_nbij' (fun w => w + w0) (fun w => w + w0)
      · intro w hw; exact mem_pts.mpr (W.add_mem (mem_pts.mp hw) hw0)
      · intro w hw; exact mem_pts.mpr (W.add_mem (mem_pts.mp hw) hw0)
      · intro w _; exact add_add_self w w0
      · intro w _; exact add_add_self w w0
      · intro w _
        have h3 : F (w + w0) = F w := by
          have h4 : ∑ γ ∈ s, β γ * chi (w + w0) γ = ∑ γ ∈ s, β γ * chi w γ := by
            apply Finset.sum_congr rfl
            intro γ hγ
            rw [chi_add_left, hs1 γ hγ, mul_one]
          simp only [hF, h4]
        have h5 : -(μ * (β a * chi (w + w0) a)) = μ * (β a * chi w a) := by
          rw [chi_add_left, ha1]; ring
        beta_reduce
        rw [h3, h5]
    have e3 : ∀ w, Real.exp (μ * (β a * chi w a)) + Real.exp (-(μ * (β a * chi w a))) =
        2 * Real.cosh μ := by
      intro w
      rw [Real.cosh_eq]
      rcases hβ a with h | h <;> rcases chi_cases w a with h' | h' <;> rw [h, h'] <;>
        simp only [mul_one, one_mul, mul_neg, neg_mul, neg_neg] <;> ring
    have e4 : 2 * ∑ w ∈ pts W, F w * Real.exp (μ * (β a * chi w a)) =
        ∑ w ∈ pts W, F w * (2 * Real.cosh μ) := by
      calc 2 * ∑ w ∈ pts W, F w * Real.exp (μ * (β a * chi w a))
          = ∑ w ∈ pts W, F w * Real.exp (μ * (β a * chi w a)) +
            ∑ w ∈ pts W, F w * Real.exp (-(μ * (β a * chi w a))) := by rw [← e2]; ring
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro w _
            rw [← mul_add, e3]
    rw [e1, Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc, ← ih hs]
    rw [← Finset.sum_mul] at e4
    linarith

/-! ## Cutting a subspace by functionals -/

/-- `{w ∈ W : w · γ = 0 for all γ ∈ S}`. -/
def cut (W : Submodule (ZMod 2) (Cube N)) (S : Finset (Cube N)) :
    Submodule (ZMod 2) (Cube N) where
  carrier := {w | w ∈ W ∧ ∀ γ ∈ S, dotMod2 w γ = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨W.add_mem ha hb, fun γ hγ => ?_⟩
    rw [dotMod2_add_left, ha' γ hγ, hb' γ hγ, add_zero]
  zero_mem' := ⟨W.zero_mem, fun γ _ => dotMod2_zero_left γ⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨W.smul_mem c ha, fun γ hγ => ?_⟩
    have : dotMod2 (c • a) γ = c * dotMod2 a γ := (dotL γ).map_smul _ _
    rw [this, ha' γ hγ, mul_zero]

lemma mem_cut {W : Submodule (ZMod 2) (Cube N)} {S : Finset (Cube N)} {w : Cube N} :
    w ∈ cut W S ↔ w ∈ W ∧ ∀ γ ∈ S, dotMod2 w γ = 0 := Iff.rfl

lemma cut_le (W : Submodule (ZMod 2) (Cube N)) (S : Finset (Cube N)) : cut W S ≤ W :=
  fun _ h => h.1

lemma finrank_le_cut (W : Submodule (ZMod 2) (Cube N)) (Λ : Finset (Cube N)) :
    Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (cut W Λ) + Λ.card := by
  let φ : W →ₗ[ZMod 2] (Λ → ZMod 2) := LinearMap.pi fun γ => (dotL γ.1).comp W.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ Λ.card := by
    refine le_trans (Submodule.finrank_le _) ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h3 : (LinearMap.ker φ).map W.subtype = cut W Λ := by
    ext x
    rw [Submodule.mem_map, mem_cut]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.2, fun γ hγ => ?_⟩
      exact congr_fun (LinearMap.mem_ker.mp hw) ⟨γ, hγ⟩
    · rintro ⟨hx, hx'⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      funext γ
      exact hx' γ.1 γ.2
  have h4 : Module.finrank (ZMod 2) (LinearMap.ker φ) = Module.finrank (ZMod 2) (cut W Λ) := by
    rw [← h3, Submodule.finrank_map_subtype_eq]
  omega

lemma pts_card_eq_pow (W : Submodule (ZMod 2) (Cube N)) :
    (pts W).card = 2 ^ Module.finrank (ZMod 2) W := by
  rw [← card_eq_pts, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]

end BinaryDPGap.HarmonicTools
