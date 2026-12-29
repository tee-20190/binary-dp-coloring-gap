module

public import BinaryDPGap.HarmonicTools

@[expose] public section

/-!
# Lemma 3 (Section 3.5): derandomized extraction

The random linear maps of Section 3.5 are chosen one row at a time by averaging over the
annihilator `H^⊥`, which gives a deterministic affine subspace with the same retention.
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.Extraction

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools

variable {N : ℕ}

private lemma card_filter_dot (S : Finset (Cube N)) (y : Cube N) :
    ((S.filter (fun x => dotMod2 x y = 0)).card : ℝ) = ∑ x ∈ S, (1 + chi x y) / 2 := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : dotMod2 x y = 0
  · rw [if_pos h, chi_eq_one_iff.mpr h]; norm_num
  · rw [if_neg h, chi_eq_neg_one h]; norm_num

/-- One averaging step over a random functional in `H^⊥`. -/
lemma halve (H : Submodule (ZMod 2) (Cube N)) (T B : Finset (Cube N)) (c : ℝ)
    (hc : c * (B.card : ℝ) ≤ 2) (hB : ∀ w ∈ B, w ∉ H) (hTB : ∀ x ∈ T, ∀ w ∈ B, x + w ∉ H) :
    ∃ y ∈ perp H, (1 / 2) * (T.card : ℝ) * (1 - c / 2 * (B.card : ℝ)) ≤
      ((T.filter (fun x => dotMod2 x y = 0)).card : ℝ) *
        (1 - c * ((B.filter (fun w => dotMod2 w y = 0)).card : ℝ)) := by
  set n : ℝ := ((perp H).card : ℝ) with hn
  have hn0 : 0 < n := perp_card_pos H
  let ι : Cube N → ℝ := fun x => if x ∈ H then 1 else 0
  have s1 : ∀ x : Cube N, ∑ y ∈ perp H, (1 + chi x y) / 2 = n / 2 * (1 + ι x) := by
    intro x
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_perp_chi]
    by_cases h : x ∈ H
    · simp only [ι, if_pos h, Finset.sum_const, nsmul_eq_mul, ← hn]; ring
    · simp only [ι, if_neg h, Finset.sum_const, nsmul_eq_mul, ← hn]; ring
  have s2 : ∀ x ∈ T, ∀ w ∈ B, ∑ y ∈ perp H, (1 + chi x y) / 2 * ((1 + chi w y) / 2) =
      n / 4 * (1 + ι x) := by
    intro x hx w hw
    have h1 : ∀ y ∈ perp H, (1 + chi x y) / 2 * ((1 + chi w y) / 2) =
        1 / 4 * (1 + chi x y) + 1 / 4 * (chi w y + chi (x + w) y) := by
      intro y _; rw [chi_add_left]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, sum_perp_chi, sum_perp_chi, sum_perp_chi,
      if_neg (hB w hw), if_neg (hTB x hx w hw)]
    by_cases h : x ∈ H
    · simp only [ι, if_pos h, Finset.sum_const, nsmul_eq_mul, ← hn]; ring
    · simp only [ι, if_neg h, Finset.sum_const, nsmul_eq_mul, ← hn]; ring
  have hG : ∑ y ∈ perp H, (∑ x ∈ T, (1 + chi x y) / 2) *
      (1 - c * ∑ w ∈ B, (1 + chi w y) / 2) =
      ∑ x ∈ T, (n / 2 * (1 + ι x)) * (1 - c / 2 * (B.card : ℝ)) := by
    have h1 : ∀ y ∈ perp H, (∑ x ∈ T, (1 + chi x y) / 2) *
        (1 - c * ∑ w ∈ B, (1 + chi w y) / 2) =
        ∑ x ∈ T, ((1 + chi x y) / 2 -
          c * ∑ w ∈ B, (1 + chi x y) / 2 * ((1 + chi w y) / 2)) := by
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_sub_distrib, s1, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl (fun w hw => s2 x hx w hw), Finset.sum_const, nsmul_eq_mul]
    ring
  have hle : ∑ _y ∈ perp H, (1 / 2) * (T.card : ℝ) * (1 - c / 2 * (B.card : ℝ)) ≤
      ∑ y ∈ perp H, (∑ x ∈ T, (1 + chi x y) / 2) *
        (1 - c * ∑ w ∈ B, (1 + chi w y) / 2) := by
    rw [hG, Finset.sum_const, nsmul_eq_mul, ← hn]
    have h2 : n * ((1 / 2) * (T.card : ℝ) * (1 - c / 2 * (B.card : ℝ))) =
        ∑ _x ∈ T, (n / 2) * (1 - c / 2 * (B.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2]
    apply Finset.sum_le_sum
    intro x _
    have h3 : 0 ≤ 1 - c / 2 * (B.card : ℝ) := by linarith
    have h4 : 0 ≤ ι x := by
      by_cases h : x ∈ H
      · simp only [ι, if_pos h]; norm_num
      · simp only [ι, if_neg h]; norm_num
    apply mul_le_mul_of_nonneg_right _ h3
    nlinarith
  obtain ⟨y, hy, h⟩ := Finset.exists_le_of_sum_le
    ⟨0, mem_perp.mpr fun h _ => dotMod2_zero_right h⟩ hle
  refine ⟨y, hy, ?_⟩
  rw [card_filter_dot, card_filter_dot]
  exact h

/-- `b` averaging steps. -/
lemma iterate (H : Submodule (ZMod 2) (Cube N)) : ∀ (b : ℕ) (T B : Finset (Cube N)),
    (0 : Cube N) ∈ T → (∀ w ∈ B, w ∉ H) → (∀ x ∈ T, ∀ w ∈ B, x + w ∉ H) →
    (B.card : ℝ) ≤ 2 ^ b →
    ∃ P : Submodule (ZMod 2) (Cube N), H ≤ P ∧
      ((2 : ℝ) ^ b)⁻¹ * (T.card : ℝ) * (1 - ((2 : ℝ) ^ b)⁻¹ * (B.card : ℝ)) ≤
        ((T.filter (fun x => x ∈ P)).card : ℝ) *
          (1 - ((B.filter (fun w => w ∈ P)).card : ℝ)) := by
  intro b
  induction b with
  | zero =>
    intro T B _ _ _ _
    refine ⟨⊤, le_top, ?_⟩
    simp
  | succ b ih =>
    intro T B h0 hB hTB hcard
    set c : ℝ := ((2 : ℝ) ^ b)⁻¹ with hcdef
    have hp : (0 : ℝ) < 2 ^ b := by positivity
    have hc0 : 0 < c := inv_pos.mpr hp
    have hcp : c * 2 ^ b = 1 := inv_mul_cancel₀ hp.ne'
    have hc2 : c * (B.card : ℝ) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hcard hc0.le
      rw [pow_succ, ← mul_assoc, hcp] at this
      linarith
    obtain ⟨y, hy, hstep⟩ := halve H T B c hc2 hB hTB
    set T' := T.filter (fun x => dotMod2 x y = 0) with hT'
    set B' := B.filter (fun x => dotMod2 x y = 0) with hB'
    have h0' : (0 : Cube N) ∈ T' := Finset.mem_filter.mpr ⟨h0, dotMod2_zero_left y⟩
    have hT'pos : (0 : ℝ) < (T'.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, h0'⟩
    have hlow : 0 ≤ (1 / 2) * (T.card : ℝ) * (1 - c / 2 * (B.card : ℝ)) := by
      apply mul_nonneg (by positivity); linarith
    have hB'le : (B'.card : ℝ) ≤ 2 ^ b := by
      have h1 : 0 ≤ 1 - c * (B'.card : ℝ) := by
        by_contra hneg
        push_neg at hneg
        have := mul_neg_of_pos_of_neg hT'pos hneg
        linarith
      have h2 := mul_le_mul_of_nonneg_left (by linarith : c * (B'.card : ℝ) ≤ 1) hp.le
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ b) c, hcp] at h2
      linarith
    obtain ⟨P', hHP', hP'⟩ := ih T' B' h0'
      (fun w hw => hB w (Finset.mem_filter.mp hw).1)
      (fun x hx w hw => hTB x (Finset.mem_filter.mp hx).1 w (Finset.mem_filter.mp hw).1) hB'le
    refine ⟨cut P' {y}, ?_, ?_⟩
    · intro h hh
      refine mem_cut.mpr ⟨hHP' hh, ?_⟩
      intro γ hγ
      rw [Finset.mem_singleton.mp hγ]
      exact mem_perp.mp hy h hh
    · have hfil : ∀ S : Finset (Cube N), S.filter (fun x => x ∈ cut P' {y}) =
          (S.filter (fun x => dotMod2 x y = 0)).filter (fun x => x ∈ P') := by
        intro S
        ext x
        simp only [Finset.mem_filter, mem_cut, Finset.mem_singleton, forall_eq]
        tauto
      rw [hfil, hfil]
      refine le_trans ?_ hP'
      have h1 := mul_le_mul_of_nonneg_left hstep hc0.le
      have h2 : ((2 : ℝ) ^ (b + 1))⁻¹ = c / 2 := by
        rw [pow_succ, mul_inv, ← hcdef]; ring
      rw [h2]
      calc c / 2 * (T.card : ℝ) * (1 - c / 2 * (B.card : ℝ))
          = c * (1 / 2 * (T.card : ℝ) * (1 - c / 2 * (B.card : ℝ))) := by ring
        _ ≤ c * ((T'.card : ℝ) * (1 - c * (B'.card : ℝ))) := h1
        _ = _ := by ring

/-- Treatment of one summand of the grouped decomposition: pigeonhole on the coset record,
    then (for a blank record) a derandomized linear map avoiding the support. -/
lemma step_one (H : Submodule (ZMod 2) (Cube N)) (z : Cube N → ℤ) (L : ℕ) (hL : 1 ≤ L)
    (hinv : ∀ x h, h ∈ H → z (x + h) = z x)
    (hS : ∃ S : Finset (Cube N), S.card ≤ L ∧ ∀ x : Cube N, z x ≠ 0 → ∃ a ∈ S, x - a ∈ H)
    (T : Finset (Cube N)) (hT : T.Nonempty) :
    ∃ (P : Submodule (ZMod 2) (Cube N)) (T' : Finset (Cube N)), T' ⊆ T ∧ T'.Nonempty ∧
      (∀ x ∈ T', ∀ y ∈ T', x - y ∈ P) ∧ (∀ x ∈ T', ∀ p ∈ P, z (x + p) = z x) ∧
      (T.card : ℝ) * (((L : ℝ) + 1)⁻¹ * ((2 : ℝ) ^ (Nat.clog 2 (4 * L) + 1))⁻¹) ≤
        (T'.card : ℝ) := by
  obtain ⟨S, hSL, hScov⟩ := hS
  choose! a ha1 ha2 using hScov
  set b := Nat.clog 2 (4 * L) with hb
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hbp : (0 : ℝ) < 2 ^ b := by positivity
  have hb4 : 4 * (L : ℝ) ≤ 2 ^ b := by
    have := Nat.le_pow_clog (b := 2) (by norm_num) (4 * L)
    exact_mod_cast this
  -- pigeonhole on the record
  let r : Cube N → Option (Cube N) := fun x => if z x ≠ 0 then some (a x) else none
  have hmaps : ∀ x ∈ T, r x ∈ Finset.insertNone S := by
    intro x _
    by_cases h : z x ≠ 0
    · simp only [r, if_pos h]
      exact Finset.some_mem_insertNone.mpr (ha1 x h)
    · simp only [r, if_neg h]
      exact Finset.none_mem_insertNone
  have hcardS : ((Finset.insertNone S).card : ℝ) ≤ (L : ℝ) + 1 := by
    rw [Finset.card_insertNone]; push_cast
    have : (S.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hSL
    linarith
  have hsum : ∑ _o ∈ Finset.insertNone S, (T.card : ℝ) * ((L : ℝ) + 1)⁻¹ ≤
      ∑ o ∈ Finset.insertNone S, ((T.filter (fun x => r x = o)).card : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_const,
      nsmul_eq_mul]
    have h1 : ((L : ℝ) + 1) * ((T.card : ℝ) * ((L : ℝ) + 1)⁻¹) = (T.card : ℝ) := by
      field_simp
    calc ((Finset.insertNone S).card : ℝ) * ((T.card : ℝ) * ((L : ℝ) + 1)⁻¹)
        ≤ ((L : ℝ) + 1) * ((T.card : ℝ) * ((L : ℝ) + 1)⁻¹) :=
          mul_le_mul_of_nonneg_right hcardS (by positivity)
      _ = _ := h1
  obtain ⟨o, _, ho⟩ := Finset.exists_le_of_sum_le
    ⟨none, Finset.none_mem_insertNone⟩ hsum
  set T0 := T.filter (fun x => r x = o) with hT0
  have hT0pos : (0 : ℝ) < (T0.card : ℝ) := lt_of_lt_of_le (by positivity) ho
  have hT0ne : T0.Nonempty := Finset.card_pos.mp (by exact_mod_cast hT0pos)
  have hrec : ∀ x ∈ T0, r x = o := fun x hx => (Finset.mem_filter.mp hx).2
  rcases o with _ | s
  · -- blank record
    have hz0 : ∀ x ∈ T0, z x = 0 := by
      intro x hx
      by_contra h
      have := hrec x hx
      simp only [r] at this
      rw [if_pos h] at this
      exact absurd this (by simp)
    obtain ⟨t, ht⟩ := hT0ne
    let T1 := T0.image (fun x => x + t)
    let B := (S.filter (fun s => z s ≠ 0)).image (fun s => s + t)
    have hinj : Function.Injective (fun x : Cube N => x + t) := add_left_injective t
    have h0 : (0 : Cube N) ∈ T1 := Finset.mem_image.mpr ⟨t, ht, cube_add_self t⟩
    have hB : ∀ w ∈ B, w ∉ H := by
      intro w hw hwH
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
      apply (Finset.mem_filter.mp hs).2
      have := hinv t _ hwH
      have he : t + (s + t) = s := by rw [add_comm s t, ← add_assoc, cube_add_self, zero_add]
      rw [he] at this
      rw [this]; exact hz0 t ht
    have hTB : ∀ x ∈ T1, ∀ w ∈ B, x + w ∉ H := by
      intro x hx w hw hwH
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
      apply (Finset.mem_filter.mp hs).2
      have := hinv x' _ hwH
      have he : x' + (x' + t + (s + t)) = s := by
        have e1 := cube_add_self x'
        have e2 := cube_add_self t
        calc x' + (x' + t + (s + t)) = (x' + x') + (t + t) + s := by abel
          _ = s := by rw [e1, e2, zero_add, zero_add]
      rw [he] at this
      rw [this]; exact hz0 x' hx'
    have hBcard : (B.card : ℝ) ≤ (L : ℝ) := by
      have h1 : B.card ≤ S.card :=
        le_trans Finset.card_image_le (Finset.card_filter_le _ _)
      exact_mod_cast le_trans h1 hSL
    obtain ⟨P, hHP, hP⟩ := iterate H b T1 B h0 hB hTB (by linarith)
    have hT1card : (T1.card : ℝ) = (T0.card : ℝ) := by
      rw [Finset.card_image_of_injective _ hinj]
    have hq : ((2 : ℝ) ^ b)⁻¹ * (B.card : ℝ) ≤ 1 / 4 := by
      rw [inv_mul_le_iff₀ hbp]; linarith
    have hlow : ((2 : ℝ) ^ b)⁻¹ * (T0.card : ℝ) * (3 / 4) ≤
        ((T1.filter (fun x => x ∈ P)).card : ℝ) *
          (1 - ((B.filter (fun w => w ∈ P)).card : ℝ)) := by
      refine le_trans ?_ hP
      rw [hT1card]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have hlowpos : 0 < ((2 : ℝ) ^ b)⁻¹ * (T0.card : ℝ) * (3 / 4) := by positivity
    have hBP : (B.filter (fun w => w ∈ P)).card = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ ((B.filter (fun w => w ∈ P)).card : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      have h2 : ((T1.filter (fun x => x ∈ P)).card : ℝ) *
          (1 - ((B.filter (fun w => w ∈ P)).card : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      linarith
    rw [hBP, Nat.cast_zero, sub_zero, mul_one] at hlow
    refine ⟨P, T0.filter (fun x => x + t ∈ P), ?_, ?_, ?_, ?_, ?_⟩
    · exact fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    · refine ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩⟩
      rw [cube_add_self]; exact P.zero_mem
    · intro x hx y hy
      have h1 := P.add_mem (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      have he : x + t + (y + t) = x - y := by
        have e2 := cube_add_self t
        calc x + t + (y + t) = x + y + (t + t) := by abel
          _ = x - y := by rw [e2, add_zero, cube_sub_eq_add]
      rwa [he] at h1
    · intro x hx p hp
      rw [hz0 x (Finset.mem_filter.mp hx).1]
      by_contra hne
      have hs1 := ha1 _ hne
      have hs2 := ha2 _ hne
      set s := a (x + p)
      have hzs : z s ≠ 0 := by
        have := hinv (x + p) _ hs2
        have he : x + p + (x + p - s) = s := by
          rw [cube_sub_eq_add, ← add_assoc, cube_add_self, zero_add]
        rw [he] at this
        rw [this]; exact hne
      have hmem : s + t ∈ B.filter (fun w => w ∈ P) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨s, Finset.mem_filter.mpr ⟨hs1, hzs⟩, rfl⟩, ?_⟩
        have h1 := P.add_mem (P.add_mem (hHP hs2) hp) (Finset.mem_filter.mp hx).2
        have he : x + p - s + p + (x + t) = s + t := by
          have e1 := cube_add_self x
          have e2 := cube_add_self p
          rw [cube_sub_eq_add]
          calc x + p + s + p + (x + t) = (x + x) + (p + p) + (s + t) := by abel
            _ = s + t := by rw [e1, e2, zero_add, zero_add]
        rwa [he] at h1
      rw [Finset.card_eq_zero] at hBP
      rw [hBP] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · have hcardeq : (T1.filter (fun x => x ∈ P)).card =
          (T0.filter (fun x => x + t ∈ P)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      rw [hcardeq] at hlow
      refine le_trans ?_ hlow
      have h2 : ((2 : ℝ) ^ (b + 1))⁻¹ = ((2 : ℝ) ^ b)⁻¹ / 2 := by
        rw [pow_succ, mul_inv]; ring
      rw [h2]
      have h3 : 0 ≤ ((2 : ℝ) ^ b)⁻¹ := by positivity
      calc (T.card : ℝ) * (((L : ℝ) + 1)⁻¹ * (((2 : ℝ) ^ b)⁻¹ / 2))
          = (T.card : ℝ) * ((L : ℝ) + 1)⁻¹ * (((2 : ℝ) ^ b)⁻¹ / 2) := by ring
        _ ≤ (T0.card : ℝ) * (((2 : ℝ) ^ b)⁻¹ / 2) :=
            mul_le_mul_of_nonneg_right ho (by positivity)
        _ ≤ ((2 : ℝ) ^ b)⁻¹ * (T0.card : ℝ) * (3 / 4) := by nlinarith [mul_nonneg h3 hT0pos.le]
  · -- recorded coset `s + H`
    have hsH : ∀ x ∈ T0, x - s ∈ H := by
      intro x hx
      have h1 := hrec x hx
      simp only [r] at h1
      by_cases h : z x ≠ 0
      · rw [if_pos h, Option.some_inj] at h1
        rw [← h1]; exact ha2 x h
      · rw [if_neg h] at h1
        exact absurd h1 (by simp)
    refine ⟨H, T0, Finset.filter_subset _ _, hT0ne, ?_, ?_, ?_⟩
    · intro x hx y hy
      have := H.sub_mem (hsH x hx) (hsH y hy)
      rwa [sub_sub_sub_cancel_right] at this
    · intro x _ p hp
      exact hinv x p hp
    · refine le_trans ?_ ho
      rw [← mul_assoc]
      apply mul_le_of_le_one_right (by positivity)
      apply inv_le_one_of_one_le₀
      exact one_le_pow₀ (by norm_num)

/-- All summands at once. -/
lemma extract_all {ι : Type*} (s : Finset ι) (H : ι → Submodule (ZMod 2) (Cube N))
    (z : ι → Cube N → ℤ) (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i)
    (hinv : ∀ i x h, h ∈ H i → z i (x + h) = z i x)
    (hS : ∀ i, ∃ S : Finset (Cube N), S.card ≤ L i ∧
      ∀ x : Cube N, z i x ≠ 0 → ∃ a ∈ S, x - a ∈ H i)
    (T : Finset (Cube N)) (hT : T.Nonempty) :
    ∃ (P : Submodule (ZMod 2) (Cube N)) (T' : Finset (Cube N)), T' ⊆ T ∧ T'.Nonempty ∧
      (∀ x ∈ T', ∀ y ∈ T', x - y ∈ P) ∧
      (∀ i ∈ s, ∀ x ∈ T', ∀ p ∈ P, z i (x + p) = z i x) ∧
      (T.card : ℝ) * ∏ i ∈ s, (((L i : ℝ) + 1)⁻¹ *
        ((2 : ℝ) ^ (Nat.clog 2 (4 * L i) + 1))⁻¹) ≤ (T'.card : ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊤, T, Finset.Subset.refl _, hT, fun _ _ _ _ => Submodule.mem_top, ?_, ?_⟩
    · intro i hi; exact absurd hi (Finset.notMem_empty _)
    · simp
  | insert i s hi ih =>
    obtain ⟨P1, T1, hT1, hT1ne, hd1, hz1, hc1⟩ := ih
    obtain ⟨P2, T2, hT2, hT2ne, hd2, hz2, hc2⟩ :=
      step_one (H i) (z i) (L i) (hL i) (hinv i) (hS i) T1 hT1ne
    refine ⟨P1 ⊓ P2, T2, hT2.trans hT1, hT2ne, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact Submodule.mem_inf.mpr ⟨hd1 x (hT2 hx) y (hT2 hy), hd2 x hx y hy⟩
    · intro j hj x hx p hp
      obtain ⟨hp1, hp2⟩ := Submodule.mem_inf.mp hp
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hz2 x hx p hp2
      · exact hz1 j hj x (hT2 hx) p hp1
    · rw [Finset.prod_insert hi]
      refine le_trans ?_ hc2
      have h0 : 0 ≤ ((L i : ℝ) + 1)⁻¹ * ((2 : ℝ) ^ (Nat.clog 2 (4 * L i) + 1))⁻¹ := by
        positivity
      have := mul_le_mul_of_nonneg_right hc1 h0
      refine le_trans (le_of_eq ?_) this
      ring

end BinaryDPGap.Extraction
