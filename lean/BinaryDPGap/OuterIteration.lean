module

public import BinaryDPGap.RigidityAndPositivity
public import BinaryDPGap.Energy
public import BinaryDPGap.MassApprox

@[expose] public section

/-!
# Section 3.4: the outer iteration

One proof serves both tracks. The only input that differs is `Dense`, the dense-translate
statement of Section 3.2 (Track B, from PFR) or Section 7 (Track A, elementary).
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.OuterIteration

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools BinaryDPGap.Energy
open BinaryDPGap.RigidityAndPositivity

variable {N : ℕ}

/-- Every set with large energy is dense on a translate of a comparable subspace. -/
def Dense (N s : ℕ) (η θ : ℝ) : Prop :=
  ∀ E : Finset (Cube N), E.Nonempty → Real.exp (-10 * (s : ℝ)) * (E.card : ℝ) ^ 3 ≤ en E →
    ∃ (V : Submodule (ZMod 2) (Cube N)) (a : Cube N),
      η * (E.card : ℝ) ≤ ((pts V).card : ℝ) ∧
      θ * ((pts V).card : ℝ) ≤ ((E.filter fun x => x - a ∈ V).card : ℝ)

/-- Markov's inequality from the uniform `L^p` bound. -/
lemma tail_bound {p : ℝ} (hp : 2 ≤ p) (U : Submodule (ZMod 2) (Cube N)) (g : Cube N → ℝ)
    (hg : (((pts U).card : ℝ)⁻¹ * ∑ w ∈ pts U, |g w| ^ p) ^ (1 / p) ≤ 1 / 16) :
    (((pts U).filter fun w => 1 / 4 ≤ |g w|).card : ℝ) ≤
      ((pts U).card : ℝ) * Real.exp (-p) := by
  have hp0 : 0 < p := by linarith
  have hm0 := pts_card_pos U
  set m : ℝ := ((pts U).card : ℝ) with hm
  have hterm : ∀ w, 0 ≤ |g w| ^ p := fun w => Real.rpow_nonneg (abs_nonneg _) _
  have hA0 : 0 ≤ m⁻¹ * ∑ w ∈ pts U, |g w| ^ p :=
    mul_nonneg (inv_nonneg.mpr hm0.le) (Finset.sum_nonneg fun w _ => hterm w)
  have h1 : m⁻¹ * ∑ w ∈ pts U, |g w| ^ p ≤ (1 / 16 : ℝ) ^ p := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hg hp0.le
    rwa [← Real.rpow_mul hA0, one_div_mul_cancel hp0.ne', Real.rpow_one] at h
  have h2 : ∑ w ∈ pts U, |g w| ^ p ≤ m * (1 / 16 : ℝ) ^ p := by
    rwa [inv_mul_le_iff₀ hm0] at h1
  have h3 : (((pts U).filter fun w => 1 / 4 ≤ |g w|).card : ℝ) * (1 / 4 : ℝ) ^ p ≤
      m * (1 / 16 : ℝ) ^ p := by
    refine le_trans ?_ h2
    calc (((pts U).filter fun w => 1 / 4 ≤ |g w|).card : ℝ) * (1 / 4 : ℝ) ^ p
        = ∑ _w ∈ (pts U).filter (fun w => 1 / 4 ≤ |g w|), (1 / 4 : ℝ) ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ (pts U).filter (fun w => 1 / 4 ≤ |g w|), |g w| ^ p := by
          apply Finset.sum_le_sum
          intro w hw
          exact Real.rpow_le_rpow (by norm_num) (Finset.mem_filter.mp hw).2 hp0.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun w _ _ => hterm w
  have h4 : (1 / 16 : ℝ) ^ p = (1 / 4 : ℝ) ^ p * (1 / 4 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h5 : 0 < (1 / 4 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) _
  rw [h4, ← mul_assoc] at h3
  refine le_trans (le_of_mul_le_mul_right h3 h5) ?_
  apply mul_le_mul_of_nonneg_left _ hm0.le
  have h6 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have h7 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h8 := Real.exp_one_lt_d9
    have h9 := Real.exp_pos (-1)
    nlinarith
  calc (1 / 4 : ℝ) ^ p ≤ (Real.exp (-1)) ^ p := Real.rpow_le_rpow (by norm_num) h6 hp0.le
    _ = Real.exp (-p) := by rw [← Real.exp_mul]; congr 1; ring

/-- A system of coset representatives. -/
lemma exists_rep (U : Submodule (ZMod 2) (Cube N)) :
    ∃ rep : Cube N → Cube N, (∀ x, x - rep x ∈ U) ∧ ∀ x y, x - y ∈ U → rep x = rep y := by
  let f := Function.surjInv (Submodule.mkQ_surjective U)
  have hf : ∀ q, U.mkQ (f q) = q := Function.surjInv_eq (Submodule.mkQ_surjective U)
  refine ⟨fun x => f (U.mkQ x), ?_, ?_⟩
  · intro x
    have h := (hf (U.mkQ x)).symm
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at h
    exact (Submodule.Quotient.eq U).mp h
  · intro x y hxy
    have h : U.mkQ x = U.mkQ y := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply]
      exact (Submodule.Quotient.eq U).mpr hxy
    change f (U.mkQ x) = f (U.mkQ y)
    rw [h]

/-- Averaging a dense translate of `V` over the cosets of `U ≤ V`. -/
lemma dense_coset {U V : Submodule (ZMod 2) (Cube N)} (hUV : U ≤ V) (E : Finset (Cube N))
    (a : Cube N) {θ : ℝ}
    (hθ : θ * ((pts V).card : ℝ) ≤ ((E.filter fun x => x - a ∈ V).card : ℝ)) :
    ∃ x0 : Cube N, θ * ((pts U).card : ℝ) ≤
      (((pts U).filter fun w => x0 + w ∈ E).card : ℝ) := by
  have h1 : ∀ w ∈ pts U, ∑ v ∈ pts V, oneE E (a + v + w) =
      ((E.filter fun x => x - a ∈ V).card : ℝ) := by
    intro w hw
    have hwV : w ∈ V := hUV (mem_pts.mp hw)
    have h2 : ((E.filter fun x => x - a ∈ V).card : ℝ) =
        ∑ x, if (x ∈ E ∧ x - a ∈ V) then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, ← sum_oneE E]
      apply Finset.sum_congr rfl
      intro x _
      unfold oneE
      by_cases hx1 : x ∈ E <;> by_cases hx2 : x - a ∈ V <;> simp [hx1, hx2]
    have h3 : ∑ v ∈ pts V, oneE E (a + v + w) =
        ∑ v, if (a + v + w ∈ E ∧ v ∈ V) then (1 : ℝ) else 0 := by
      rw [← sum_oneE (pts V)]
      apply Finset.sum_congr rfl
      intro v _
      unfold oneE
      by_cases hx1 : a + v + w ∈ E <;> by_cases hx2 : v ∈ V <;> simp [hx1, hx2, mem_pts]
    rw [h2, h3]
    refine Fintype.sum_equiv (Equiv.addRight (a + w)) _ _ fun v => ?_
    have e1 : v + (a + w) = a + v + w := by abel
    have e2 : a + v + w - a = v + w := by abel
    have hiff : (a + v + w ∈ E ∧ v ∈ V) ↔
        (v + (a + w) ∈ E ∧ v + (a + w) - a ∈ V) := by
      rw [e1, e2]
      constructor
      · intro h; exact ⟨h.1, V.add_mem h.2 hwV⟩
      · intro h
        have h4 := V.sub_mem h.2 hwV
        rw [add_sub_cancel_right] at h4
        exact ⟨h.1, h4⟩
    exact if_congr hiff rfl rfl
  have h2 : ∑ _v ∈ pts V, θ * ((pts U).card : ℝ) ≤
      ∑ v ∈ pts V, (((pts U).filter fun w => a + v + w ∈ E).card : ℝ) := by
    have h3 : ∀ v ∈ pts V, (((pts U).filter fun w => a + v + w ∈ E).card : ℝ) =
        ∑ w ∈ pts U, oneE E (a + v + w) := by
      intro v _
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      unfold oneE
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h3, Finset.sum_comm, Finset.sum_congr rfl h1, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h4 := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg (α := ℝ) (pts U).card)
    calc ((pts V).card : ℝ) * (θ * ((pts U).card : ℝ))
        = ((pts U).card : ℝ) * (θ * ((pts V).card : ℝ)) := by ring
      _ ≤ _ := h4
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le ⟨0, mem_pts.mpr V.zero_mem⟩ h2
  exact ⟨a + v, hv⟩

lemma sum_fiber_le {α β : Type*} [DecidableEq β] [Fintype β] (A : Finset α) (f : α → β)
    (T : Finset β) : ∑ b ∈ T, ((A.filter fun a => f a = b).card : ℝ) ≤ (A.card : ℝ) := by
  have h1 : A.card = ∑ b : β, (A.filter fun a => f a = b).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  rw [h1, Nat.cast_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => Nat.cast_nonneg _

/-- The number of cosets of `U` on which `v` is nonzero, when `uZ = v` on most of each. -/
lemma coset_count (U : Submodule (ZMod 2) (Cube N)) (uZ v : Cube N → ℤ)
    (hv : ∀ x h, h ∈ U → v (x + h) = v x)
    (E : Finset (Cube N)) (hE : ∀ x, x ∈ E ↔ uZ x ≠ 0)
    (hhalf : ∀ x, (((pts U).filter fun w => uZ (x + w) ≠ v x).card : ℝ) ≤
      ((pts U).card : ℝ) / 2) :
    ∃ S : Finset (Cube N), (S.card : ℝ) * ((pts U).card : ℝ) ≤ 2 * E.card ∧
      ∀ x, v x ≠ 0 → ∃ a ∈ S, x - a ∈ U := by
  obtain ⟨rep, hr1, hr2⟩ := exists_rep U
  let S : Finset (Cube N) := (Finset.univ.filter fun x => v x ≠ 0).image rep
  refine ⟨S, ?_, ?_⟩
  · have h1 : ∀ s0 ∈ S, ((pts U).card : ℝ) / 2 ≤ ((E.filter fun e => rep e = s0).card : ℝ) := by
      intro s0 hs0
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs0
      have hvy : v y ≠ 0 := (Finset.mem_filter.mp hy).2
      have hvr : v (rep y) = v y := by
        have h := hv (rep y) _ (hr1 y)
        rw [add_sub_cancel] at h
        exact h.symm
      have h2 := Finset.card_filter_add_card_filter_not (s := pts U)
        (fun w => uZ (rep y + w) ≠ v (rep y))
      have h3 : ((pts U).filter fun w => ¬ uZ (rep y + w) ≠ v (rep y)).card ≤
          (E.filter fun e => rep e = rep y).card := by
        apply Finset.card_le_card_of_injOn (fun w => rep y + w)
        · intro w hw
          obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
          apply Finset.mem_coe.mpr
          refine Finset.mem_filter.mpr ⟨(hE _).mpr ?_, ?_⟩
          · rw [not_not.mp hw2, hvr]; exact hvy
          · apply hr2
            have h4 := U.sub_mem (mem_pts.mp hw1) (hr1 y)
            have e : rep y + w - y = w - (y - rep y) := by abel
            rw [e]; exact h4
        · intro w _ w' _ h
          exact add_left_cancel h
      have h4 := hhalf (rep y)
      have h5 : (((pts U).filter fun w => uZ (rep y + w) ≠ v (rep y)).card : ℝ) +
          (((pts U).filter fun w => ¬ uZ (rep y + w) ≠ v (rep y)).card : ℝ) =
          ((pts U).card : ℝ) := by exact_mod_cast h2
      have h6 : (((pts U).filter fun w => ¬ uZ (rep y + w) ≠ v (rep y)).card : ℝ) ≤
          ((E.filter fun e => rep e = rep y).card : ℝ) := by exact_mod_cast h3
      linarith
    have h7 := le_trans (Finset.sum_le_sum h1) (sum_fiber_le E rep S)
    rw [Finset.sum_const, nsmul_eq_mul] at h7
    linarith
  · intro x hx
    exact ⟨rep x, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), hr1 x⟩

set_option maxHeartbeats 1600000 in
/-- One step of the outer iteration. -/
lemma outer_step {s : ℕ} (hs : 1 ≤ s) {p η θ : ℝ} (hp : 104 * (s : ℝ) ≤ p) (hη : 0 < η)
    (hθ : Real.exp (-p) < θ) (hD : Dense N s η θ) (u : Cube N → ℝ) (uZ : Cube N → ℤ) {τ : ℝ}
    (hnorm : spectralNorm u ≤ (s : ℝ)) (hτ0 : 0 ≤ τ) (hclose : ∀ x, |u x - (uZ x : ℝ)| ≤ τ)
    (hτ : τ + (2 * (s : ℝ) + 2) * Real.exp (-p) ≤ Real.exp (-100 * (s : ℝ)))
    (hne : ∃ x, uZ x ≠ 0) :
    ∃ (U : Submodule (ZMod 2) (Cube N)) (v : Cube N → ℤ) (L : ℕ), 1 ≤ L ∧
      (∀ x h, h ∈ U → v (x + h) = v x) ∧
      (∃ S : Finset (Cube N), S.card ≤ L ∧ ∀ x, v x ≠ 0 → ∃ a ∈ S, x - a ∈ U) ∧
      7 / 8 ≤ spectralNorm (cosetAvg U u) ∧
      (∀ x, |cosetAvg U u x - (v x : ℝ)| ≤ τ + (2 * (s : ℝ) + 2) * Real.exp (-p)) ∧
      Real.log (2 * (L : ℝ)) ≤ Real.log (4 / η) +
        1024 * p * s * spectralNorm (cosetAvg U u) := by
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hp2 : 2 ≤ p := by linarith
  have hκ0 : 0 < Real.exp (-p) := Real.exp_pos _
  have hsmall := exp_small hsr
  have hKnn : 0 ≤ (2 * (s : ℝ) + 2) * Real.exp (-p) := by positivity
  have hτs : τ ≤ Real.exp (-100 * (s : ℝ)) := by linarith
  have hτ1 : τ ≤ 1 / 100 := by linarith
  let E : Finset (Cube N) := Finset.univ.filter fun x => uZ x ≠ 0
  have hE : ∀ x, x ∈ E ↔ uZ x ≠ 0 := by intro x; simp [E]
  have hEne : E.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (hE x).mpr hx⟩
  have hen := energy_bound hs u uZ hnorm (fun x => le_trans (hclose x) hτs) E hE hEne
  obtain ⟨V, a, hV1, hV2⟩ := hD E hEne hen
  obtain ⟨U, hUV, hcod, hgood⟩ := MassApprox.mass_approx hp2 hs u hnorm V
  have hm0 := pts_card_pos U
  set m : ℝ := ((pts U).card : ℝ) with hm
  let v : Cube N → ℤ := fun x => round (cosetAvg U u x)
  have hv : ∀ x h, h ∈ U → v (x + h) = v x := by
    intro x h hh
    change round (cosetAvg U u (x + h)) = round (cosetAvg U u x)
    rw [cosetAvg_add u x hh]
  -- few points where the integer function differs from the rounded average
  have hcount : ∀ x, (((pts U).filter fun w => uZ (x + w) ≠ v x).card : ℝ) ≤
      m * Real.exp (-p) := by
    intro x
    refine le_trans ?_ (tail_bound hp2 U (fun w => u (x + w) - cosetAvg U u (x + w)) (hgood x))
    have hle : ((pts U).filter fun w => uZ (x + w) ≠ v x).card ≤
        ((pts U).filter fun w => 1 / 4 ≤ |u (x + w) - cosetAvg U u (x + w)|).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hw1, ?_⟩
      rw [cosetAvg_add u x (mem_pts.mp hw1)]
      set r := cosetAvg U u x with hr
      have h1 : |r - (v x : ℝ)| ≤ 1 / 2 := abs_sub_round r
      have h2 : (1 : ℝ) ≤ |(uZ (x + w) : ℝ) - (v x : ℝ)| := by
        have : (1 : ℤ) ≤ |uZ (x + w) - v x| := Int.one_le_abs (sub_ne_zero.mpr hw2)
        exact_mod_cast this
      have h3 := hclose (x + w)
      have h4 : |(uZ (x + w) : ℝ) - (v x : ℝ)| ≤
          |(uZ (x + w) : ℝ) - u (x + w)| + |u (x + w) - r| + |r - (v x : ℝ)| := by
        have e : (uZ (x + w) : ℝ) - (v x : ℝ) =
            ((uZ (x + w) : ℝ) - u (x + w)) + (u (x + w) - r) + (r - (v x : ℝ)) := by ring
        rw [e]
        refine le_trans (abs_add_le _ _) ?_
        linarith [abs_add_le ((uZ (x + w) : ℝ) - u (x + w)) (u (x + w) - r)]
      rw [abs_sub_comm (uZ (x + w) : ℝ) (u (x + w))] at h4
      linarith
    exact_mod_cast hle
  have hκhalf : Real.exp (-p) ≤ 1 / 2 := by
    have h1 : Real.exp (-p) ≤ Real.exp (-100 * (s : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  -- the coset average is close to its rounding
  have hround : ∀ x, |cosetAvg U u x - (v x : ℝ)| ≤ τ + (2 * (s : ℝ) + 2) * Real.exp (-p) := by
    intro x
    have h1 : cosetAvg U u x - (v x : ℝ) = m⁻¹ * ∑ w ∈ pts U, (u (x + w) - (v x : ℝ)) := by
      rw [cosetAvg_eq_pts, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hm,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul]
    have hvb : |(v x : ℝ)| ≤ s + 1 / 2 := by
      have h2 := abs_sub_round (cosetAvg U u x)
      have h3 := abs_le_spectralNorm (cosetAvg U u) x
      have h4 : spectralNorm (cosetAvg U u) ≤ spectralNorm u := by
        have := spectralNorm_sub_cosetAvg U u
        have h5 := spectralNorm_nonneg (fun x => u x - cosetAvg U u x)
        linarith
      have h5 := abs_sub_abs_le_abs_sub (v x : ℝ) (cosetAvg U u x)
      rw [abs_sub_comm] at h5
      change |cosetAvg U u x - (v x : ℝ)| ≤ 1 / 2 at h2
      linarith
    have h2 : ∀ w ∈ pts U, |u (x + w) - (v x : ℝ)| ≤
        τ + (2 * (s : ℝ) + 2) * (if uZ (x + w) ≠ v x then 1 else 0) := by
      intro w _
      have h3 := hclose (x + w)
      by_cases hw : uZ (x + w) ≠ v x
      · rw [if_pos hw]
        have h4 := abs_le_spectralNorm u (x + w)
        have h5 := abs_sub (u (x + w)) (v x : ℝ)
        linarith
      · rw [if_neg hw, ← not_not.mp hw]
        linarith
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hm0), inv_mul_le_iff₀ hm0]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum h2) ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hm, ← Finset.mul_sum]
    have h3 : ∑ w ∈ pts U, (if uZ (x + w) ≠ v x then (1 : ℝ) else 0) =
        (((pts U).filter fun w => uZ (x + w) ≠ v x).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left (hcount x) (by positivity : 0 ≤ 2 * (s : ℝ) + 2)
    linarith
  -- the dense coset forces a large average
  have hmass : 7 / 8 ≤ spectralNorm (cosetAvg U u) := by
    obtain ⟨x0, hx0⟩ := dense_coset hUV E a hV2
    have hvx0 : v x0 ≠ 0 := by
      intro h0
      have h1 : ((pts U).filter fun w => x0 + w ∈ E) =
          ((pts U).filter fun w => uZ (x0 + w) ≠ v x0) := by
        apply Finset.filter_congr
        intro w _
        rw [hE, h0]
      rw [h1] at hx0
      have h2 := le_trans hx0 (hcount x0)
      rw [← hm, mul_comm θ m] at h2
      have h3 := le_of_mul_le_mul_left h2 hm0
      linarith
    have h1 : (1 : ℝ) ≤ |(v x0 : ℝ)| := by exact_mod_cast Int.one_le_abs hvx0
    have h2 := hround x0
    have h3 := abs_le_spectralNorm (cosetAvg U u) x0
    have h4 := abs_sub_abs_le_abs_sub (v x0 : ℝ) (cosetAvg U u x0)
    rw [abs_sub_comm] at h4
    linarith
  obtain ⟨S, hS1, hS2⟩ := coset_count U uZ v hv E hE fun x => by
    refine le_trans (hcount x) ?_
    have := mul_le_mul_of_nonneg_left hκhalf hm0.le
    linarith
  -- `v` is not identically zero, so `S` is nonempty
  have hSpos : 1 ≤ S.card := by
    obtain ⟨x0, hx0⟩ := dense_coset hUV E a hV2
    have hvx0 : v x0 ≠ 0 := by
      intro h0
      have h1 : ((pts U).filter fun w => x0 + w ∈ E) =
          ((pts U).filter fun w => uZ (x0 + w) ≠ v x0) := by
        apply Finset.filter_congr
        intro w _
        rw [hE, h0]
      rw [h1] at hx0
      have h2 := le_trans hx0 (hcount x0)
      rw [← hm, mul_comm θ m] at h2
      have h3 := le_of_mul_le_mul_left h2 hm0
      linarith
    obtain ⟨b, hb, _⟩ := hS2 x0 hvx0
    exact Finset.card_pos.mpr ⟨b, hb⟩
  refine ⟨U, v, S.card, hSpos, hv, ⟨S, le_refl _, hS2⟩, hmass, hround, ?_⟩
  have hfr : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) V := Submodule.finrank_mono hUV
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hfr
  have hVm : ((pts V).card : ℝ) = m * 2 ^ j := by
    rw [hm, pts_card_eq_pow, pts_card_eq_pow, hj, pow_add]
    push_cast; rfl
  have hjle : (j : ℝ) ≤ 1024 * p * s * spectralNorm (cosetAvg U u) := by
    rw [hj] at hcod
    push_cast at hcod
    linarith
  have hL : 2 * (S.card : ℝ) ≤ 4 / η * 2 ^ j := by
    have h1 : (2 * (S.card : ℝ)) * m ≤ (4 / η * 2 ^ j) * m := by
      have h2 : (E.card : ℝ) ≤ (m * 2 ^ j) / η := by
        rw [le_div_iff₀ hη, ← hVm]; linarith
      calc (2 * (S.card : ℝ)) * m = 2 * ((S.card : ℝ) * m) := by ring
        _ ≤ 2 * (2 * ((m * 2 ^ j) / η)) := by linarith
        _ = (4 / η * 2 ^ j) * m := by ring
    exact le_of_mul_le_mul_right h1 hm0
  have hLpos : (0 : ℝ) < 2 * (S.card : ℝ) := by
    have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
    linarith
  calc Real.log (2 * (S.card : ℝ)) ≤ Real.log (4 / η * 2 ^ j) := Real.log_le_log hLpos hL
    _ = Real.log (4 / η) + j * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    _ ≤ Real.log (4 / η) + j := by
        have h1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) j)
        linarith
    _ ≤ _ := by linarith

/-- The outer iteration: `uZ` is a sum of at most `n` pieces with controlled total cost. -/
lemma iterate {s : ℕ} (hs : 1 ≤ s) {p η θ : ℝ} (hp : 104 * (s : ℝ) ≤ p) (hη : 0 < η)
    (hη1 : η ≤ 1) (hθ : Real.exp (-p) < θ) (hD : Dense N s η θ) (n : ℕ) :
    ∀ (u : Cube N → ℝ) (uZ : Cube N → ℤ) (τ : ℝ), spectralNorm u ≤ (s : ℝ) →
      spectralNorm u ≤ 7 / 8 * (n : ℝ) → 0 ≤ τ → (∀ x, |u x - (uZ x : ℝ)| ≤ τ) →
      2 ^ n * (τ + (2 * (s : ℝ) + 2) * Real.exp (-p)) ≤ Real.exp (-100 * (s : ℝ)) →
      ∃ (ℓ : ℕ) (H : Fin ℓ → Submodule (ZMod 2) (Cube N)) (z : Fin ℓ → Cube N → ℤ)
        (L : Fin ℓ → ℕ), ℓ ≤ n ∧ (∀ i, 1 ≤ L i) ∧ (∀ i x h, h ∈ H i → z i (x + h) = z i x) ∧
        (∀ i, ∃ S : Finset (Cube N), S.card ≤ L i ∧
          ∀ x : Cube N, z i x ≠ 0 → ∃ a ∈ S, x - a ∈ H i) ∧
        (∀ x, uZ x = ∑ i, z i x) ∧
        ∑ i, Real.log (2 * (L i : ℝ)) ≤ n * Real.log (4 / η) +
          1024 * p * s * spectralNorm u := by
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hp0 : 0 < p := by linarith
  have hlogη : 0 ≤ Real.log (4 / η) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hη]; linarith
  have hsmall := exp_small hsr
  have hKnn : 0 ≤ (2 * (s : ℝ) + 2) * Real.exp (-p) := by positivity
  have hzero : ∀ (n : ℕ) (u : Cube N → ℝ) (uZ : Cube N → ℤ), (∀ x, uZ x = 0) →
      ∃ (ℓ : ℕ) (H : Fin ℓ → Submodule (ZMod 2) (Cube N)) (z : Fin ℓ → Cube N → ℤ)
        (L : Fin ℓ → ℕ), ℓ ≤ n ∧ (∀ i, 1 ≤ L i) ∧ (∀ i x h, h ∈ H i → z i (x + h) = z i x) ∧
        (∀ i, ∃ S : Finset (Cube N), S.card ≤ L i ∧
          ∀ x : Cube N, z i x ≠ 0 → ∃ a ∈ S, x - a ∈ H i) ∧
        (∀ x, uZ x = ∑ i, z i x) ∧
        ∑ i, Real.log (2 * (L i : ℝ)) ≤ n * Real.log (4 / η) +
          1024 * p * s * spectralNorm u := by
    intro n u uZ h0
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Nat.zero_le _,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩
    · intro x; rw [h0]; simp
    · have h1 := spectralNorm_nonneg u
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
  induction n with
  | zero =>
    intro u uZ τ _ hn _ hclose hτ
    apply hzero
    intro x
    have h1 := abs_le_spectralNorm u x
    rw [Nat.cast_zero, mul_zero] at hn
    have h2 := hclose x
    rw [pow_zero, one_mul] at hτ
    by_contra hne
    have h3 : (1 : ℝ) ≤ |(uZ x : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h4 := abs_sub_abs_le_abs_sub (uZ x : ℝ) (u x)
    rw [abs_sub_comm] at h4
    linarith
  | succ n ih =>
    intro u uZ τ hus hn hτ0 hclose hτ
    by_cases h0 : ∀ x, uZ x = 0
    · exact hzero _ u uZ h0
    push_neg at h0
    have hK2 : τ + (2 * (s : ℝ) + 2) * Real.exp (-p) ≤ Real.exp (-100 * (s : ℝ)) := by
      refine le_trans ?_ hτ
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    obtain ⟨U, v, L0, hL0, hv, hS, hmass, hround, hlog⟩ :=
      outer_step hs hp hη hθ hD u uZ hus hτ0 hclose hK2 h0
    have hdrop := spectralNorm_sub_cosetAvg U u
    have hUnn := spectralNorm_nonneg (cosetAvg U u)
    obtain ⟨ℓ, H, z, L, hℓ, hLp, hinv, hsup, hrep, hcost⟩ :=
      ih (fun x => u x - cosetAvg U u x) (fun x => uZ x - v x)
        (2 * τ + (2 * (s : ℝ) + 2) * Real.exp (-p)) (by rw [hdrop]; linarith)
        (by rw [hdrop]; push_cast at hn; linarith) (by positivity)
        (by
          intro x
          push_cast
          have e : u x - cosetAvg U u x - ((uZ x : ℝ) - (v x : ℝ)) =
              (u x - (uZ x : ℝ)) - (cosetAvg U u x - (v x : ℝ)) := by ring
          rw [e]
          have h1 := abs_sub (u x - (uZ x : ℝ)) (cosetAvg U u x - (v x : ℝ))
          have h2 := hclose x
          have h3 := hround x
          linarith)
        (by
          refine le_trans (le_of_eq ?_) hτ
          rw [pow_succ]; ring)
    refine ⟨ℓ + 1, Fin.cons U H, Fin.cons v z, Fin.cons L0 L, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hL0
      · simpa using hLp j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hv
      · simpa using hinv j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hS
      · simpa using hsup j
    · intro x
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hrep x]; ring
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hdrop] at hcost
      push_cast
      have e : 1024 * p * s * (spectralNorm u - spectralNorm (cosetAvg U u)) =
          1024 * p * s * spectralNorm u - 1024 * p * s * spectralNorm (cosetAvg U u) := by ring
      rw [e] at hcost
      linarith

/-- **Section 3.4**, for either dense-translate input. -/
theorem grouped_decomp {s : ℕ} (hs : 1 ≤ s) {p η θ : ℝ} (hp : 104 * (s : ℝ) ≤ p) (hη : 0 < η)
    (hη1 : η ≤ 1) (hθ : Real.exp (-p) < θ) (hD : Dense N s η θ) (f : Cube N → ℝ)
    (hf : IsIntValued f) (hfs : spectralNorm f ≤ (s : ℝ)) :
    ∃ (ℓ : ℕ) (gd : GroupedDecomp N f ℓ), ℓ ≤ 2 * s ∧
      totalLogCost gd ≤ 2 * s * Real.log (4 / η) + 1024 * p * s * s := by
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hp0 : 0 < p := by linarith
  choose fZ hfZ using hf
  have hpow : (2 : ℝ) ^ (2 * s) * (0 + (2 * (s : ℝ) + 2) * Real.exp (-p)) ≤
      Real.exp (-100 * (s : ℝ)) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2 : (2 : ℝ) ^ (2 * s) ≤ Real.exp (2 * s) := by
      calc (2 : ℝ) ^ (2 * s) ≤ (Real.exp 1) ^ (2 * s) := pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp (2 * s) := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
    have h3 : 2 * (s : ℝ) + 2 ≤ Real.exp (2 * s) := by
      have h4 := Real.add_one_le_exp (s : ℝ)
      have h5 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add]; congr 1; ring
      rw [h5]; nlinarith
    rw [zero_add]
    calc (2 : ℝ) ^ (2 * s) * ((2 * (s : ℝ) + 2) * Real.exp (-p))
        ≤ Real.exp (2 * s) * (Real.exp (2 * s) * Real.exp (-p)) := by
          apply mul_le_mul h2 _ (by positivity) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (2 * s + (2 * s + -p)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-100 * (s : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨ℓ, H, z, L, hℓ, hLp, hinv, hsup, hrep, hcost⟩ :=
    iterate hs hp hη hη1 hθ hD (2 * s) f fZ 0 hfs (by push_cast; linarith) (le_refl _)
      (by intro x; rw [hfZ]; simp) hpow
  refine ⟨ℓ, ⟨H, z, L, hLp, hinv, hsup, ?_⟩, hℓ, ?_⟩
  · intro x
    rw [hfZ x, hrep x]; push_cast; rfl
  · unfold totalLogCost
    refine le_trans hcost ?_
    have h1 := mul_le_mul_of_nonneg_left hfs (by positivity : (0 : ℝ) ≤ 1024 * p * s)
    push_cast
    linarith

/-- The extraction loss is at most a constant multiple of the logarithmic cost. -/
lemma loss_le {ℓ : ℕ} {f : Cube N → ℝ} (gd : GroupedDecomp N f ℓ) :
    extractionLoss gd ≤ 1 + 8 * totalLogCost gd := by
  unfold extractionLoss totalLogCost
  rw [Finset.mul_sum]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)),
      Real.logb 2 ((gd.L i : ℝ) + 1) + (bitBudget (gd.L i) : ℝ) + 1 ≤
        8 * Real.log (2 * (gd.L i : ℝ)) := by
    intro i _
    have hL : (1 : ℝ) ≤ (gd.L i : ℝ) := by exact_mod_cast gd.L_pos i
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hd := Real.log_two_gt_d9
    set y : ℝ := Real.logb 2 (2 * (gd.L i : ℝ)) with hy
    have h1 : Real.logb 2 ((gd.L i : ℝ) + 1) ≤ y :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have hy1 : 1 ≤ y := by
      rw [hy, Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
      linarith
    have h2 : (bitBudget (gd.L i) : ℝ) ≤ y + 2 := by
      unfold bitBudget
      have hbig : 1 < 4 * gd.L i := by have := gd.L_pos i; omega
      have h3 := Nat.pow_pred_clog_lt_self 2 hbig
      have hcpos : 0 < Nat.clog 2 (4 * gd.L i) := Nat.clog_pos (by norm_num) (by omega)
      set c := Nat.clog 2 (4 * gd.L i) with hc
      have h4 : (2 : ℝ) ^ ((c : ℝ) - 1) ≤ 2 * (2 * (gd.L i : ℝ)) := by
        have h5 : ((2 ^ c.pred : ℕ) : ℝ) ≤ ((4 * gd.L i : ℕ) : ℝ) := by exact_mod_cast h3.le
        have h6 : ((c.pred : ℕ) : ℝ) = (c : ℝ) - 1 := by
          have h7 : c.pred + 1 = c := Nat.succ_pred_eq_of_pos hcpos
          have h8 : ((c.pred : ℕ) : ℝ) + 1 = (c : ℝ) := by exact_mod_cast h7
          linarith
        rw [← h6, Real.rpow_natCast]
        push_cast at h5
        linarith
      have h5 : (c : ℝ) - 1 ≤ Real.logb 2 (2 * (2 * (gd.L i : ℝ))) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
        exact h4
      have h6 : Real.logb 2 (2 * (2 * (gd.L i : ℝ))) = 1 + y := by
        rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
      rw [h6] at h5
      linarith
    have h3 : Real.log (2 * (gd.L i : ℝ)) = y * Real.log 2 := by
      rw [hy, Real.logb]; field_simp
    rw [h3]
    nlinarith
  linarith [Finset.sum_le_sum h]

end BinaryDPGap.OuterIteration
