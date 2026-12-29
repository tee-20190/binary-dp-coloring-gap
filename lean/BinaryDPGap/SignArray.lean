module

public import BinaryDPGap.SmallExact

@[expose] public section

/-!
# The `3 × 3` sign array of Section 8

Pure finite algebra: from the pair-product and mixed-coefficient identities for the nine
edges at `k = 4` we produce the matrices `C` and `D` with `V C Vᵀ + W D Wᵀ = 0`.
-/

open Finset Matrix

namespace BinaryDPGap.SignArray

open BinaryDPGap.SmallExact

private lemma same_of_mul {x y : ℝ} (hx : x = 1 ∨ x = -1) (h : x * y = 1) : y = x := by
  rcases hx with rfl | rfl <;> linarith

private lemma opp_of_mul {x y : ℝ} (hx : x = 1 ∨ x = -1) (h : x * y = -1) : y = -x := by
  rcases hx with rfl | rfl <;> linarith

/-- Diagonal case: pair products are `-1` exactly on the diagonal. -/
lemma sign_array_diag (p q : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j a, p i j a = 1 ∨ p i j a = -1) (hq : ∀ i j b, q i j b = 1 ∨ q i j b = -1)
    (h1 : ∀ i j a a', a ≠ i → a' ≠ i → a ≠ a' → p i j a * p i j a' = if i = j then -1 else 1)
    (h2 : ∀ i j b b', b ≠ j → b' ≠ j → b ≠ b' → q i j b * q i j b' = if i = j then -1 else 1)
    (h3 : ∀ a b, ∑ i, ∑ j, (if i ≠ a ∧ j ≠ b then p i j a * q i j b else 0) = 0) :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      (∀ a : Fin 3, C a a = 0) ∧ (∀ i : Fin 3, d i = 1 ∨ d i = -1) ∧
      V3 * C * V3ᵀ + W3 * Matrix.diagonal d * W3ᵀ = 0 := by
  have p01 : p 0 1 2 = p 0 1 1 :=
    same_of_mul (hp _ _ _) (by simpa using h1 0 1 1 2 (by decide) (by decide) (by decide))
  have p02 : p 0 2 2 = p 0 2 1 :=
    same_of_mul (hp _ _ _) (by simpa using h1 0 2 1 2 (by decide) (by decide) (by decide))
  have p10 : p 1 0 2 = p 1 0 0 :=
    same_of_mul (hp _ _ _) (by simpa using h1 1 0 0 2 (by decide) (by decide) (by decide))
  have p12 : p 1 2 2 = p 1 2 0 :=
    same_of_mul (hp _ _ _) (by simpa using h1 1 2 0 2 (by decide) (by decide) (by decide))
  have p20 : p 2 0 1 = p 2 0 0 :=
    same_of_mul (hp _ _ _) (by simpa using h1 2 0 0 1 (by decide) (by decide) (by decide))
  have p21 : p 2 1 1 = p 2 1 0 :=
    same_of_mul (hp _ _ _) (by simpa using h1 2 1 0 1 (by decide) (by decide) (by decide))
  have p00 : p 0 0 2 = -p 0 0 1 :=
    opp_of_mul (hp _ _ _) (by simpa using h1 0 0 1 2 (by decide) (by decide) (by decide))
  have p11 : p 1 1 2 = -p 1 1 0 :=
    opp_of_mul (hp _ _ _) (by simpa using h1 1 1 0 2 (by decide) (by decide) (by decide))
  have p22 : p 2 2 1 = -p 2 2 0 :=
    opp_of_mul (hp _ _ _) (by simpa using h1 2 2 0 1 (by decide) (by decide) (by decide))
  have q01 : q 0 1 2 = q 0 1 0 :=
    same_of_mul (hq _ _ _) (by simpa using h2 0 1 0 2 (by decide) (by decide) (by decide))
  have q02 : q 0 2 1 = q 0 2 0 :=
    same_of_mul (hq _ _ _) (by simpa using h2 0 2 0 1 (by decide) (by decide) (by decide))
  have q10 : q 1 0 2 = q 1 0 1 :=
    same_of_mul (hq _ _ _) (by simpa using h2 1 0 1 2 (by decide) (by decide) (by decide))
  have q12 : q 1 2 1 = q 1 2 0 :=
    same_of_mul (hq _ _ _) (by simpa using h2 1 2 0 1 (by decide) (by decide) (by decide))
  have q20 : q 2 0 2 = q 2 0 1 :=
    same_of_mul (hq _ _ _) (by simpa using h2 2 0 1 2 (by decide) (by decide) (by decide))
  have q21 : q 2 1 2 = q 2 1 0 :=
    same_of_mul (hq _ _ _) (by simpa using h2 2 1 0 2 (by decide) (by decide) (by decide))
  have q00 : q 0 0 2 = -q 0 0 1 :=
    opp_of_mul (hq _ _ _) (by simpa using h2 0 0 1 2 (by decide) (by decide) (by decide))
  have q11 : q 1 1 2 = -q 1 1 0 :=
    opp_of_mul (hq _ _ _) (by simpa using h2 1 1 0 2 (by decide) (by decide) (by decide))
  have q22 : q 2 2 1 = -q 2 2 0 :=
    opp_of_mul (hq _ _ _) (by simpa using h2 2 2 0 1 (by decide) (by decide) (by decide))
  refine ⟨!![0, p 0 1 1 * q 0 1 0, p 0 2 1 * q 0 2 0;
             p 1 0 0 * q 1 0 1, 0, p 1 2 0 * q 1 2 0;
             p 2 0 0 * q 2 0 1, p 2 1 0 * q 2 1 0, 0],
    ![p 0 0 1 * q 0 0 1, p 1 1 0 * q 1 1 0, p 2 2 0 * q 2 2 0], ?_, ?_, ?_⟩
  · intro a; fin_cases a <;> simp
  · intro i
    have hmul : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (x * y = 1 ∨ x * y = -1) := by
      intro x y hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    fin_cases i
    · exact hmul _ _ (hp 0 0 1) (hq 0 0 1)
    · exact hmul _ _ (hp 1 1 0) (hq 1 1 0)
    · exact hmul _ _ (hp 2 2 0) (hq 2 2 0)
  · have e00 := h3 0 0
    have e01 := h3 0 1
    have e02 := h3 0 2
    have e10 := h3 1 0
    have e11 := h3 1 1
    have e12 := h3 1 2
    have e20 := h3 2 0
    have e21 := h3 2 1
    have e22 := h3 2 2
    simp [Fin.sum_univ_three, p01, p02, p10, p12, p20, p21, p00, p11, p22,
      q01, q02, q10, q12, q20, q21, q00, q11, q22] at e00 e01 e02 e10 e11 e12 e20 e21 e22
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, V3, W3, Matrix.diagonal_apply] <;>
      linarith

/-- General case, reduced to the diagonal one by permuting the second index. -/
lemma sign_array (p q : Fin 3 → Fin 3 → Fin 3 → ℝ) (c : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j a, p i j a = 1 ∨ p i j a = -1) (hq : ∀ i j b, q i j b = 1 ∨ q i j b = -1)
    (hc : ∀ i j, c i j = 1 ∨ c i j = -1)
    (h1 : ∀ i j a a', a ≠ i → a' ≠ i → a ≠ a' → p i j a * p i j a' = c i j)
    (h2 : ∀ i j b b', b ≠ j → b' ≠ j → b ≠ b' → q i j b * q i j b' = c i j)
    (hrow : ∀ i, ∑ j, c i j = 1) (hcol : ∀ j, ∑ i, c i j = 1)
    (h3 : ∀ a b, ∑ i, ∑ j, (if i ≠ a ∧ j ≠ b then p i j a * q i j b else 0) = 0) :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      (∀ a : Fin 3, C a a = 0) ∧ (∀ i : Fin 3, d i = 1 ∨ d i = -1) ∧
      V3 * C * V3ᵀ + W3 * Matrix.diagonal d * W3ᵀ = 0 := by
  have hex : ∀ i, ∃ j, c i j = -1 ∧ ∀ j', j' ≠ j → c i j' = 1 := by
    intro i
    have hr := hrow i
    rw [Fin.sum_univ_three] at hr
    have hall : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → ∀ j, P j := by
      intro P h0 h1 h2 j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    rcases hc i 0 with h0 | h0 <;> rcases hc i 1 with h1 | h1 <;> rcases hc i 2 with h2 | h2 <;>
      rw [h0, h1, h2] at hr <;> norm_num at hr
    · exact ⟨2, h2, hall _ (fun _ => h0) (fun _ => h1) (fun h => absurd rfl h)⟩
    · exact ⟨1, h1, hall _ (fun _ => h0) (fun h => absurd rfl h) (fun _ => h2)⟩
    · exact ⟨0, h0, hall _ (fun h => absurd rfl h) (fun _ => h1) (fun _ => h2)⟩
  choose f hf1 hf2 using hex
  have hle : ∀ i j, c i j ≤ 1 := by
    intro i j; rcases hc i j with h | h <;> rw [h]; norm_num
  have hinj : Function.Injective f := by
    intro i i' hii
    by_contra hne
    have hs := hcol (f i)
    have h1' := hf1 i
    have h2' := hf1 i'
    rw [← hii] at h2'
    have hlt : ∑ l, c l (f i) ≤ ∑ l : Fin 3, (if l = i ∨ l = i' then (-1 : ℝ) else 1) := by
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : l = i ∨ l = i'
      · rw [if_pos hl]
        rcases hl with rfl | rfl
        · exact h1'.le
        · exact h2'.le
      · rw [if_neg hl]; exact hle _ _
    have hval : ∀ i i' : Fin 3, i ≠ i' →
        ∑ l : Fin 3, (if l = i ∨ l = i' then (-1 : ℝ) else 1) = -1 := by
      intro i i' h
      fin_cases i <;> fin_cases i' <;> simp [Fin.sum_univ_three] at h ⊢
    rw [hval i i' hne, hs] at hlt
    norm_num at hlt
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hπ : ∀ i, π i = f i := fun i => rfl
  have hcπ : ∀ i j, c i (π j) = if i = j then -1 else 1 := by
    intro i j
    by_cases h : i = j
    · subst h; rw [if_pos rfl]; exact hf1 i
    · rw [if_neg h]
      apply hf2 i
      rw [hπ]
      exact fun he => h (hinj he).symm
  apply sign_array_diag (fun i j a => p i (π j) a) (fun i j b => q i (π j) (π b))
    (fun i j a => hp _ _ _) (fun i j b => hq _ _ _)
  · intro i j a a' ha ha' haa
    rw [h1 i (π j) a a' ha ha' haa, hcπ]
  · intro i j b b' hb hb' hbb
    rw [h2 i (π j) (π b) (π b') (fun h => hb (π.injective h)) (fun h => hb' (π.injective h))
      (fun h => hbb (π.injective h)), hcπ]
  · intro a b
    refine Eq.trans ?_ (h3 a (π b))
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp π (fun j => if i ≠ a ∧ j ≠ π b then p i j a * q i j (π b) else 0)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ne_eq, π.injective.eq_iff]

end BinaryDPGap.SignArray
