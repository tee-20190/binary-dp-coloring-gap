module

public import BinaryDPGap.Energy

@[expose] public section

/-!
# Section 3.2: the elementary Balog–Szemerédi–Gowers extraction
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.BSG

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools BinaryDPGap.Energy

variable {N : ℕ}

lemma add_self_add (a b : Cube N) : a + (a + b) = b := by
  rw [← add_assoc, cube_add_self, zero_add]

/-- Number of representations `z = a + b` with `a, b ∈ E`. -/
noncomputable def rho (E : Finset (Cube N)) (z : Cube N) : ℝ :=
  ∑ a, oneE E a * oneE E (a + z)

lemma rho_nonneg (E : Finset (Cube N)) (z : Cube N) : 0 ≤ rho E z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (oneE_nonneg _ _) (oneE_nonneg _ _)

lemma rho_le (E : Finset (Cube N)) (z : Cube N) : rho E z ≤ E.card := by
  rw [← oneE_sum]
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_of_le_one_right (oneE_nonneg _ _) (oneE_le_one _ _)

lemma sum_shift (a : Cube N) (F : Cube N → ℝ) : ∑ z, F (a + z) = ∑ z, F z :=
  Equiv.sum_comp (Equiv.addLeft a) F

lemma rho_sum (E : Finset (Cube N)) : ∑ z, rho E z = (E.card : ℝ) ^ 2 := by
  unfold rho
  rw [Finset.sum_comm]
  have h1 : ∀ a, ∑ z, oneE E a * oneE E (a + z) = oneE E a * E.card := by
    intro a
    rw [← Finset.mul_sum, sum_shift a (oneE E), oneE_sum]
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_mul, oneE_sum, sq]

lemma en_eq (E : Finset (Cube N)) : en E = ∑ z, rho E z ^ 2 := by
  unfold en
  calc ∑ a, ∑ b, ∑ c, oneE E a * oneE E b * oneE E c * oneE E (a + b + c)
      = ∑ a, ∑ z, ∑ c, oneE E a * oneE E (a + z) * oneE E c * oneE E (c + z) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← sum_shift a]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro c _
        rw [add_self_add, add_comm z c]
    _ = ∑ z, ∑ a, ∑ c, oneE E a * oneE E (a + z) * oneE E c * oneE E (c + z) :=
        Finset.sum_comm
    _ = ∑ z, rho E z ^ 2 := by
        apply Finset.sum_congr rfl
        intro z _
        rw [sq]
        unfold rho
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro c _
        ring

lemma edge_count (E D : Finset (Cube N)) :
    ∑ b ∈ E, ∑ a ∈ E, oneE D (a + b) = ∑ z ∈ D, rho E z := by
  have h : ∀ a, ∑ z, oneE D z * oneE E (a + z) = ∑ b ∈ E, oneE D (a + b) := by
    intro a
    rw [← sum_shift a, ← sum_oneE E]
    apply Finset.sum_congr rfl
    intro b _
    rw [add_self_add, mul_comm]
  calc ∑ b ∈ E, ∑ a ∈ E, oneE D (a + b) = ∑ a ∈ E, ∑ b ∈ E, oneE D (a + b) := Finset.sum_comm
    _ = ∑ a ∈ E, ∑ z, oneE D z * oneE E (a + z) := Finset.sum_congr rfl fun a _ => (h a).symm
    _ = ∑ a, oneE E a * ∑ z, oneE D z * oneE E (a + z) := (sum_oneE E _).symm
    _ = ∑ z, oneE D z * rho E z := by
        simp only [rho, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = _ := sum_oneE D _

lemma sum_filter_shift (E D : Finset (Cube N)) (b : Cube N) (F : Cube N → ℝ) :
    ∑ a ∈ E.filter (fun a => a + b ∈ D), F a = ∑ a ∈ E, oneE D (a + b) * F a := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  unfold oneE
  split_ifs <;> simp

lemma sum_fiber_le {α β : Type*} [DecidableEq β] [Fintype β] (A : Finset α) (f : α → β)
    (T : Finset β) : ∑ b ∈ T, ((A.filter fun a => f a = b).card : ℝ) ≤ (A.card : ℝ) := by
  have h1 : A.card = ∑ b : β, (A.filter fun a => f a = b).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  rw [h1, Nat.cast_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => Nat.cast_nonneg _

set_option maxHeartbeats 1600000 in
/-- **Balog–Szemerédi–Gowers** on the cube, with explicit polynomial constants. -/
theorem bsg (E : Finset (Cube N)) (hne : E.Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hen : δ * (E.card : ℝ) ^ 3 ≤ en E) :
    ∃ Y ⊆ E, Y.Nonempty ∧ δ / 8 * (E.card : ℝ) ≤ (Y.card : ℝ) ∧
      ((sumset Y Y).card : ℝ) * δ ^ 10 ≤ 2 ^ 30 * (Y.card : ℝ) := by
  have hn0 : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  set n : ℝ := (E.card : ℝ) with hn
  let D : Finset (Cube N) := Finset.univ.filter fun z => δ * n / 2 ≤ rho E z
  have mD : ∀ z, z ∈ D ↔ δ * n / 2 ≤ rho E z := by intro z; simp [D]
  have hDcard : (D.card : ℝ) * (δ * n / 2) ≤ n ^ 2 := by
    calc (D.card : ℝ) * (δ * n / 2) = ∑ _z ∈ D, δ * n / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ D, rho E z := Finset.sum_le_sum fun z hz => (mD z).mp hz
      _ ≤ ∑ z, rho E z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun z _ _ => rho_nonneg E z
      _ = n ^ 2 := rho_sum E
  have hMass : δ / 2 * n ^ 2 ≤ ∑ z ∈ D, rho E z := by
    have h1 := Finset.sum_sdiff (f := fun z => rho E z ^ 2) (Finset.subset_univ D)
    have h2 : ∑ z ∈ Finset.univ \ D, rho E z ^ 2 ≤ δ * n / 2 * n ^ 2 := by
      calc ∑ z ∈ Finset.univ \ D, rho E z ^ 2
          ≤ ∑ z ∈ Finset.univ \ D, δ * n / 2 * rho E z := by
            apply Finset.sum_le_sum
            intro z hz
            have hz' : ¬ δ * n / 2 ≤ rho E z := fun h =>
              (Finset.mem_sdiff.mp hz).2 ((mD z).mpr h)
            rw [sq]
            exact mul_le_mul_of_nonneg_right (not_le.mp hz').le (rho_nonneg E z)
        _ ≤ ∑ z, δ * n / 2 * rho E z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun z _ _ => mul_nonneg (by positivity) (rho_nonneg E z)
        _ = δ * n / 2 * n ^ 2 := by rw [← Finset.mul_sum, rho_sum]
    have h3 : ∑ z ∈ D, rho E z ^ 2 ≤ n * ∑ z ∈ D, rho E z := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (rho_le E z) (rho_nonneg E z)
    rw [en_eq] at hen
    have h4 : n * (δ / 2 * n ^ 2) ≤ n * ∑ z ∈ D, rho E z := by
      have h5 : n * (δ / 2 * n ^ 2) = δ * n ^ 3 - δ * n / 2 * n ^ 2 := by ring
      rw [h5]
      linarith
    exact le_of_mul_le_mul_left h4 hn0
  let d : Cube N → ℝ := oneE D
  have hd0 : ∀ z, 0 ≤ d z := oneE_nonneg D
  set α : ℝ := δ / 2 with hα
  have hα0 : 0 < α := by positivity
  set β : ℝ := α ^ 2 / 256 with hβ
  have hβ0 : 0 < β := by positivity
  let cn : Cube N → Cube N → ℝ := fun a c => ∑ b ∈ E, d (a + b) * d (c + b)
  let bd : Cube N → Cube N → ℝ := fun a c => if cn a c < β * n then 1 else 0
  have hbd0 : ∀ a c, 0 ≤ bd a c := by
    intro a c; simp only [bd]; split_ifs <;> norm_num
  let bc : Cube N → ℝ := fun b => ∑ a ∈ E, ∑ c ∈ E, d (a + b) * d (c + b) * bd a c
  have hbc0 : ∀ b, 0 ≤ bc b := fun b => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (hd0 _) (hd0 _)) (hbd0 a c)
  have hbc : ∑ b ∈ E, bc b ≤ β * n * n ^ 2 := by
    have h1 : ∑ b ∈ E, bc b = ∑ a ∈ E, ∑ c ∈ E, bd a c * cn a c := by
      simp only [bc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      simp only [cn]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [h1]
    calc ∑ a ∈ E, ∑ c ∈ E, bd a c * cn a c ≤ ∑ _a ∈ E, ∑ _c ∈ E, β * n := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro c _
          simp only [bd]
          split_ifs with h
          · rw [one_mul]; exact h.le
          · rw [zero_mul]; positivity
      _ = β * n * n ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← hn]; ring
  let deg : Cube N → ℝ := fun b => ∑ a ∈ E, d (a + b)
  have hdeg : α * n ^ 2 ≤ ∑ b ∈ E, deg b := by
    have h := edge_count E D
    change α * n ^ 2 ≤ ∑ b ∈ E, ∑ a ∈ E, oneE D (a + b)
    rw [h]; exact hMass
  obtain ⟨b0, _, hF⟩ : ∃ b ∈ E, α * β * n ^ 2 ≤ deg b * (2 * β * n) - α * bc b := by
    apply Finset.exists_le_of_sum_le hne
    have e1 : ∑ _b ∈ E, α * β * n ^ 2 = n * (α * β * n ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have e2 : ∑ b ∈ E, (deg b * (2 * β * n) - α * bc b) =
        (∑ b ∈ E, deg b) * (2 * β * n) - α * ∑ b ∈ E, bc b := by
      rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_right hdeg (by positivity : 0 ≤ 2 * β * n)
    have h2 := mul_le_mul_of_nonneg_left hbc hα0.le
    have h3 : n * (α * β * n ^ 2) = α * n ^ 2 * (2 * β * n) - α * (β * n * n ^ 2) := by ring
    rw [e1, e2, h3]; linarith
  let S : Finset (Cube N) := E.filter fun a => a + b0 ∈ D
  have hSE : S ⊆ E := Finset.filter_subset _ _
  set σ : ℝ := (S.card : ℝ) with hσ
  have hσdeg : σ = deg b0 := by
    have h := sum_filter_shift E D b0 (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  have hbcS : bc b0 = ∑ a ∈ S, ∑ c ∈ S, bd a c := by
    change _ = ∑ a ∈ E.filter (fun a => a + b0 ∈ D), ∑ c ∈ E.filter (fun a => a + b0 ∈ D), bd a c
    rw [sum_filter_shift]
    apply Finset.sum_congr rfl
    intro a _
    rw [sum_filter_shift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    change d (a + b0) * d (c + b0) * bd a c = d (a + b0) * (d (c + b0) * bd a c)
    ring
  rw [← hσdeg] at hF
  have hσlow : α * n / 2 ≤ σ := by
    have h1 : 0 ≤ α * bc b0 := mul_nonneg hα0.le (hbc0 b0)
    have h2 : (2 * β * n) * (α * n / 2) ≤ (2 * β * n) * σ := by
      have h3 : (2 * β * n) * (α * n / 2) = α * β * n ^ 2 := by ring
      rw [h3]; linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσlow
  have hbcσ : bc b0 ≤ σ ^ 2 / 64 := by
    have h1 : α * bc b0 ≤ α * (α * n * σ / 128) := by
      have h2 : α * (α * n * σ / 128) = σ * (2 * β * n) := by rw [hβ]; ring
      rw [h2]
      have : 0 ≤ α * β * n ^ 2 := by positivity
      linarith
    have h3 := le_of_mul_le_mul_left h1 hα0
    have h4 := mul_le_mul_of_nonneg_right hσlow hσ0.le
    nlinarith
  let xb : Cube N → ℝ := fun a => ∑ c ∈ S, bd a c
  have hxb0 : ∀ a, 0 ≤ xb a := fun a => Finset.sum_nonneg fun c _ => hbd0 a c
  let Y : Finset (Cube N) := S.filter fun a => xb a ≤ σ / 4
  have hYS : Y ⊆ S := Finset.filter_subset _ _
  have hYlow : σ / 2 ≤ (Y.card : ℝ) := by
    have h1 : ((S \ Y).card : ℝ) * (σ / 4) ≤ bc b0 := by
      calc ((S \ Y).card : ℝ) * (σ / 4) = ∑ _a ∈ S \ Y, σ / 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ S \ Y, xb a := by
            apply Finset.sum_le_sum
            intro a ha
            obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
            by_contra hlt
            push_neg at hlt
            exact ha2 (Finset.mem_filter.mpr ⟨ha1, hlt.le⟩)
        _ ≤ ∑ a ∈ S, xb a := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun a _ _ => hxb0 a
        _ = bc b0 := hbcS.symm
    have h2 : ((S \ Y).card : ℝ) + (Y.card : ℝ) = σ := by
      rw [hσ]
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hYS
    have h3 : ((S \ Y).card : ℝ) * (σ / 4) ≤ σ / 16 * (σ / 4) := by
      refine le_trans h1 (le_trans hbcσ (le_of_eq ?_)); ring
    have h4 := le_of_mul_le_mul_right h3 (by positivity : 0 < σ / 4)
    linarith
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by linarith
  have hYne : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYpos)
  -- walks of length four
  let CN : Cube N → Cube N → Finset (Cube N) := fun a c =>
    E.filter fun b => a + b ∈ D ∧ c + b ∈ D
  have hCN : ∀ a c, ((CN a c).card : ℝ) = cn a c := by
    intro a c
    simp only [CN, cn, d]
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold oneE
    by_cases h1 : a + b ∈ D <;> by_cases h2 : c + b ∈ D <;> simp [h1, h2]
  let D4 : Finset (Cube N × Cube N × Cube N × Cube N) := D ×ˢ D ×ˢ D ×ˢ D
  let q4 : Cube N × Cube N × Cube N × Cube N → Cube N := fun q => q.1 + q.2.1 + q.2.2.1 + q.2.2.2
  have hwalk : ∀ z ∈ sumset Y Y,
      σ / 2 * (β * n) ^ 2 ≤ ((D4.filter fun q => q4 q = z).card : ℝ) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset.mp hz
    have hxa : xb a ≤ σ / 4 := (Finset.mem_filter.mp ha).2
    have hxb : xb b ≤ σ / 4 := (Finset.mem_filter.mp hb).2
    let C : Finset (Cube N) := S.filter fun c => β * n ≤ cn a c ∧ β * n ≤ cn b c
    have hC : σ / 2 ≤ (C.card : ℝ) := by
      have h1 : ∑ c ∈ S, (1 - bd a c - bd b c) ≤ (C.card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_le_sum
        intro c _
        simp only [bd]
        by_cases h1 : cn a c < β * n
        · rw [if_pos h1]
          have h3 : ¬ (β * n ≤ cn a c ∧ β * n ≤ cn b c) := fun h => absurd h.1 (not_le.mpr h1)
          rw [if_neg h3]
          split_ifs <;> norm_num
        · rw [if_neg h1]
          by_cases h2 : cn b c < β * n
          · have h3 : ¬ (β * n ≤ cn a c ∧ β * n ≤ cn b c) :=
              fun h => absurd h.2 (not_le.mpr h2)
            rw [if_pos h2, if_neg h3]; norm_num
          · rw [if_neg h2, if_pos ⟨not_lt.mp h1, not_lt.mp h2⟩]; norm_num
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← hσ] at h1
      change σ - xb a - xb b ≤ _ at h1
      linarith
    let T : Finset (Σ _ : Cube N, Cube N × Cube N) := C.sigma fun c => CN a c ×ˢ CN b c
    have hT : σ / 2 * (β * n) ^ 2 ≤ (T.card : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc σ / 2 * (β * n) ^ 2 ≤ (C.card : ℝ) * (β * n) ^ 2 :=
            mul_le_mul_of_nonneg_right hC (by positivity)
        _ = ∑ _c ∈ C, (β * n) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ C, (((CN a c ×ˢ CN b c).card : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro c hc
            obtain ⟨_, hc1, hc2⟩ := Finset.mem_filter.mp hc
            rw [Finset.card_product, Nat.cast_mul, hCN, hCN, sq]
            exact mul_le_mul hc1 hc2 (by positivity) (le_trans (by positivity) hc1)
    refine le_trans hT ?_
    have hle : T.card ≤ (D4.filter fun q => q4 q = a + b).card := by
      apply Finset.card_le_card_of_injOn
        (fun x : (Σ _ : Cube N, Cube N × Cube N) =>
          (a + x.2.1, x.1 + x.2.1, x.1 + x.2.2, b + x.2.2))
      · rintro ⟨c, p, q⟩ hx
        obtain ⟨_, hx2⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hx)
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hx2
        obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
        apply Finset.mem_coe.mpr
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr ⟨hp2,
            Finset.mem_product.mpr ⟨hq2, hq1⟩⟩⟩
        · change a + p + (c + p) + (c + q) + (b + q) = a + b
          have e1 := cube_add_self p
          have e2 := cube_add_self c
          have e3 := cube_add_self q
          calc a + p + (c + p) + (c + q) + (b + q)
              = a + b + (p + p) + (c + c) + (q + q) := by abel
            _ = a + b := by rw [e1, e2, e3, add_zero, add_zero, add_zero]
      · rintro ⟨c, p, q⟩ _ ⟨c', p', q'⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨h1, h2, h3, _⟩ := heq
        have hp := add_left_cancel h1
        subst hp
        have hc := add_right_cancel h2
        subst hc
        have hq := add_left_cancel h3
        subst hq
        rfl
    exact_mod_cast hle
  have hfin : ((sumset Y Y).card : ℝ) * (σ / 2 * (β * n) ^ 2) ≤ (D.card : ℝ) ^ 4 := by
    calc ((sumset Y Y).card : ℝ) * (σ / 2 * (β * n) ^ 2)
        = ∑ _z ∈ sumset Y Y, σ / 2 * (β * n) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ sumset Y Y, ((D4.filter fun q => q4 q = z).card : ℝ) := Finset.sum_le_sum hwalk
      _ ≤ (D4.card : ℝ) := sum_fiber_le D4 q4 _
      _ = (D.card : ℝ) ^ 4 := by
          have h : D4.card = D.card * (D.card * (D.card * D.card)) := by
            change (D ×ˢ D ×ˢ D ×ˢ D).card = _
            rw [Finset.card_product, Finset.card_product, Finset.card_product]
          rw [h, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; ring
  refine ⟨Y, hYS.trans hSE, hYne, ?_, ?_⟩
  · have : δ / 8 * n = α * n / 2 / 2 := by rw [hα]; ring
    rw [this]; linarith
  · set x : ℝ := ((sumset Y Y).card : ℝ) with hx
    have hx0 : 0 ≤ x := Nat.cast_nonneg _
    have h1 : (D.card : ℝ) * δ ≤ 2 * n := by
      have h2 : ((D.card : ℝ) * δ) * n ≤ 2 * n * n := by
        have h3 : ((D.card : ℝ) * δ) * n = 2 * ((D.card : ℝ) * (δ * n / 2)) := by ring
        rw [h3]; nlinarith
      exact le_of_mul_le_mul_right h2 hn0
    have h2 : ((D.card : ℝ) * δ) ^ 4 ≤ (2 * n) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    have h3 : x * (α * n / 4 * (β * n) ^ 2) ≤ (D.card : ℝ) ^ 4 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hx0) hfin
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have h4 : x * (α * n / 4 * (β * n) ^ 2) * δ ^ 4 ≤ (2 * n) ^ 4 := by
      refine le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) ?_
      rw [← mul_pow]; exact h2
    have h5 : (n ^ 3) * (x * δ ^ 9) ≤ (n ^ 3) * (2 ^ 27 * n) := by
      have e1 : x * (α * n / 4 * (β * n) ^ 2) * δ ^ 4 = (n ^ 3) * (x * δ ^ 9) / 2 ^ 23 := by
        rw [hβ, hα]; ring
      rw [e1] at h4
      have e2 : (n ^ 3) * (2 ^ 27 * n) = 2 ^ 23 * (2 * n) ^ 4 := by ring
      rw [e2]
      rw [div_le_iff₀ (by positivity)] at h4
      linarith
    have h6 := le_of_mul_le_mul_left h5 (by positivity : 0 < n ^ 3)
    have h7 := mul_le_mul_of_nonneg_right h6 hδ0.le
    have h8 : δ * n ≤ 8 * (Y.card : ℝ) := by
      have : δ * n = 4 * (α * n / 2) := by rw [hα]; ring
      rw [this]; linarith
    have e3 : x * δ ^ 10 = x * δ ^ 9 * δ := by ring
    rw [e3]
    refine le_trans h7 ?_
    have e4 : 2 ^ 27 * n * δ = 2 ^ 27 * (δ * n) := by ring
    rw [e4]
    linarith

end BinaryDPGap.BSG
