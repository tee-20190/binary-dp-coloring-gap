module

public import BinaryDPGap.Definitions

@[expose] public section

/-!
# Exact Small-Case Formal Proofs (0 `sorry`s, 0 `native_decide`)

This module gives complete, kernel-checked proofs of all four exact finite / algebraic
building blocks in Section 8 of the manuscript:
  1. `bk10_canAntipodalCover` & `mTilde2_four_le_ten`: the 10-edge Bernshteyn–Kostochka
     gadget on 8 vertices (`m̃₂(4) ≤ 10`), proved via pure case-splitting on `(y, z)`
     and a 16-case truth-table reduction without `native_decide`.
  2. `three_by_three_impossibility`: the exact `3 × 3` matrix contradiction
     `V C Vᵀ + W D Wᵀ = 0 ⇒ C = -(W D Wᵀ)` with `diag(C) = 0` impossible for all
     `D = diag(d₁, d₂, d₃)` with `dᵢ ∈ {±1}`.
  3. `even_k_ge_six_prod_lt` & `k4_unique_partition`: the arithmetic partition bound
     `∏ᵢ (aᵢ + 1) ≤ 3^(k/2) < 2^(k-1) + 1` for all even `k ≥ 6`, and uniqueness of
     `[2, 2]` at `k = 4`.
  4. `cnf6_canUnaryCover` & `mTilde2Prime_two_le_six`: the explicit 6-clause
     distinct-support unsatisfiable Boolean 2-CNF witness on 5 variables (`m̃₂'(2) ≤ 6`).

Zero `sorry`s, zero custom `axiom`s, zero `native_decide`, zero `admit`.
-/

open Finset Matrix

namespace BinaryDPGap.SmallExact

/-! ## 1. The 10-edge Bernshteyn–Kostochka `k = 4` upper-bound gadget (`m̃₂(4) ≤ 10`) -/

def bkEdge0 : Edge 8 := {0, 1, 6, 7}
def bkEdge1 : Edge 8 := {1, 2, 6, 7}
def bkEdge2 : Edge 8 := {2, 0, 6, 7}
def bkEdge3 : Edge 8 := {0, 1, 2, 6}
def bkEdge4 : Edge 8 := {0, 1, 2, 7}
def bkEdge5 : Edge 8 := {3, 4, 6, 7}
def bkEdge6 : Edge 8 := {4, 5, 6, 7}
def bkEdge7 : Edge 8 := {5, 3, 6, 7}
def bkEdge8 : Edge 8 := {3, 4, 5, 6}
def bkEdge9 : Edge 8 := {3, 4, 5, 7}

def bk10Edges : Finset (Edge 8) :=
  {bkEdge0, bkEdge1, bkEdge2, bkEdge3, bkEdge4,
   bkEdge5, bkEdge6, bkEdge7, bkEdge8, bkEdge9}

def bk10Word (E : Edge 8) : Fin 8 → Bool :=
  if E = bkEdge0 then fun i => if i = 1 then true else false
  else if E = bkEdge1 then fun i => if i = 2 then true else false
  else if E = bkEdge2 then fun i => if i = 0 then true else false
  else if E = bkEdge3 then fun _ => false
  else if E = bkEdge4 then fun i => if i = 0 ∨ i = 1 ∨ i = 2 then true else false
  else if E = bkEdge5 then fun i => if i = 4 ∨ i = 7 then true else false
  else if E = bkEdge6 then fun i => if i = 5 ∨ i = 7 then true else false
  else if E = bkEdge7 then fun i => if i = 3 ∨ i = 7 then true else false
  else if E = bkEdge8 then fun _ => false
  else fun _ => true

lemma bk10Edges_card : bk10Edges.card = 10 := by decide

lemma bk10Edges_uniform : IsUniform 4 bk10Edges := by
  intro E hE
  simp only [bk10Edges, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma bk10Word_e0 (i : Fin 8) :
    bk10Word bkEdge0 i = if i = 1 then true else false := by
  fin_cases i <;> decide

private lemma bk10Word_e1 (i : Fin 8) :
    bk10Word bkEdge1 i = if i = 2 then true else false := by
  fin_cases i <;> decide

private lemma bk10Word_e2 (i : Fin 8) :
    bk10Word bkEdge2 i = if i = 0 then true else false := by
  fin_cases i <;> decide

private lemma bk10Word_e3 (i : Fin 8) : bk10Word bkEdge3 i = false := by
  fin_cases i <;> decide

private lemma bk10Word_e4 (i : Fin 8) :
    bk10Word bkEdge4 i = if i = 0 ∨ i = 1 ∨ i = 2 then true else false := by
  fin_cases i <;> decide

private lemma bk10Word_e5 (i : Fin 8) :
    bk10Word bkEdge5 i = if i = 4 ∨ i = 7 then true else false := by
  fin_cases i <;> decide

private lemma bk10Word_e6 (i : Fin 8) :
    bk10Word bkEdge6 i = if i = 5 ∨ i = 7 then true else false := by
  fin_cases i <;> decide

private lemma bk10Word_e7 (i : Fin 8) :
    bk10Word bkEdge7 i = if i = 3 ∨ i = 7 then true else false := by
  fin_cases i <;> decide

private lemma bk10Word_e8 (i : Fin 8) : bk10Word bkEdge8 i = false := by
  fin_cases i <;> decide

private lemma bk10Word_e9 (i : Fin 8) : bk10Word bkEdge9 i = true := by
  fin_cases i <;> decide

/-- Five-edge inequality gadget: on a triple `(a, b, c)` and bit `y`, one of the
    five antipodal patterns holds (pure 16-case propositional reduction). -/
private lemma five_edge_dichotomy (a b c y : Bool) :
    ((a = false ∧ b = true ∧ y = false) ∨ (a = true ∧ b = false ∧ y = true)) ∨
    ((b = false ∧ c = true ∧ y = false) ∨ (b = true ∧ c = false ∧ y = true)) ∨
    ((c = false ∧ a = true ∧ y = false) ∨ (c = true ∧ a = false ∧ y = true)) ∨
    ((a = false ∧ b = false ∧ c = false ∧ y = false) ∨
      (a = true ∧ b = true ∧ c = true ∧ y = true)) ∨
    ((a = true ∧ b = true ∧ c = true ∧ y = false) ∨
      (a = false ∧ b = false ∧ c = false ∧ y = true)) := by
  cases a <;> cases b <;> cases c <;> cases y <;> simp

theorem bk10_covers : AntipodalCovers bk10Edges bk10Word := by
  intro x
  by_cases hyz : x 6 = x 7
  · -- First five-edge copy handles `y = z`.
    rcases five_edge_dichotomy (x 0) (x 1) (x 2) (x 6) with
      (⟨h0, h1, h6⟩ | ⟨h0, h1, h6⟩) |
      (⟨h1, h2, h6⟩ | ⟨h1, h2, h6⟩) |
      (⟨h2, h0, h6⟩ | ⟨h2, h0, h6⟩) |
      (⟨h0, h1, h2, h6⟩ | ⟨h0, h1, h2, h6⟩) |
      (⟨h0, h1, h2, h6⟩ | ⟨h0, h1, h2, h6⟩)
    · refine ⟨bkEdge0, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge0, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e0, h0, h1, h6, ← hyz]
    · refine ⟨bkEdge0, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge0, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e0, h0, h1, h6, ← hyz]
    · refine ⟨bkEdge1, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge1, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e1, h1, h2, h6, ← hyz]
    · refine ⟨bkEdge1, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge1, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e1, h1, h2, h6, ← hyz]
    · refine ⟨bkEdge2, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge2, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e2, h2, h0, h6, ← hyz]
    · refine ⟨bkEdge2, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge2, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e2, h2, h0, h6, ← hyz]
    · refine ⟨bkEdge3, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge3, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e3, h0, h1, h2, h6]
    · refine ⟨bkEdge3, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge3, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e3, h0, h1, h2, h6]
    · refine ⟨bkEdge4, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge4, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e4, h0, h1, h2, h6, ← hyz]
    · refine ⟨bkEdge4, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge4, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e4, h0, h1, h2, h6, ← hyz]
  · -- Second five-edge copy (with `z` flipped) handles `y ≠ z`.
    have hz : x 7 = !(x 6) := by
      cases h6 : x 6 <;> cases h7 : x 7 <;> simp_all
    rcases five_edge_dichotomy (x 3) (x 4) (x 5) (x 6) with
      (⟨h3, h4, h6⟩ | ⟨h3, h4, h6⟩) |
      (⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩) |
      (⟨h5, h3, h6⟩ | ⟨h5, h3, h6⟩) |
      (⟨h3, h4, h5, h6⟩ | ⟨h3, h4, h5, h6⟩) |
      (⟨h3, h4, h5, h6⟩ | ⟨h3, h4, h5, h6⟩)
    · refine ⟨bkEdge5, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge5, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e5, h3, h4, h6, hz]
    · refine ⟨bkEdge5, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge5, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e5, h3, h4, h6, hz]
    · refine ⟨bkEdge6, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge6, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e6, h4, h5, h6, hz]
    · refine ⟨bkEdge6, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge6, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e6, h4, h5, h6, hz]
    · refine ⟨bkEdge7, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge7, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e7, h5, h3, h6, hz]
    · refine ⟨bkEdge7, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge7, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e7, h5, h3, h6, hz]
    · refine ⟨bkEdge8, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge8, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e8, h3, h4, h5, h6]
    · refine ⟨bkEdge8, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge8, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e8, h3, h4, h5, h6]
    · refine ⟨bkEdge9, by simp [bk10Edges], Or.inl fun a ha => ?_⟩
      simp only [bkEdge9, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e9, h3, h4, h5, h6, hz]
    · refine ⟨bkEdge9, by simp [bk10Edges], Or.inr fun a ha => ?_⟩
      simp only [bkEdge9, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [bk10Word_e9, h3, h4, h5, h6, hz]

theorem bk10_canAntipodalCover : CanAntipodalCover 4 10 :=
  ⟨8, bk10Edges, bk10Edges_card, bk10Edges_uniform, bk10Word, bk10_covers⟩

theorem mTilde2_four_le_ten : mTilde2 4 ≤ 10 :=
  mTilde2_le_of_canCover bk10_canAntipodalCover

/-! ## 2. Exact `3 × 3` matrix impossibility `V C Vᵀ + W D Wᵀ = 0` -/

/-- `V = J - I` on `Fin 3`. -/
def V3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j then 0 else 1

/-- Explicit inverse `V⁻¹ = (1/2) J - I` on `Fin 3`. -/
noncomputable def V3Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j then -(1 / 2 : ℝ) else (1 / 2 : ℝ)

/-- Oriented pair-difference matrix `W` with zero column sums and support `J - I`. -/
def W3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else -1

lemma V3_symm : V3ᵀ = V3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V3]

lemma V3Inv_symm : V3Invᵀ = V3Inv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V3Inv]

lemma V3Inv_mul_V3 : V3Inv * V3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V3, V3Inv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;> norm_num

lemma V3_mul_V3Inv : V3 * V3Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V3, V3Inv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;> norm_num

lemma V3_mul_W3 : V3 * W3 = -W3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V3, W3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma V3Inv_mul_W3 : V3Inv * W3 = -W3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V3Inv, W3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma W3_transpose_mul_V3Inv_transpose : W3ᵀ * V3Invᵀ = -W3ᵀ := by
  rw [← Matrix.transpose_mul, V3Inv_mul_W3, Matrix.transpose_neg]

lemma V3_transpose_mul_V3Inv_transpose : V3ᵀ * V3Invᵀ = 1 := by
  rw [← Matrix.transpose_mul, V3Inv_mul_V3, Matrix.transpose_one]

theorem matrix_eq_implies_C_eq_neg_WDWt (C : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (h : V3 * C * V3ᵀ + W3 * Matrix.diagonal d * W3ᵀ = 0) :
    C = -(W3 * Matrix.diagonal d * W3ᵀ) := by
  have h1 : V3Inv * (V3 * C * V3ᵀ + W3 * Matrix.diagonal d * W3ᵀ) * V3Invᵀ = 0 := by
    rw [h, Matrix.mul_zero, Matrix.zero_mul]
  rw [Matrix.mul_add, Matrix.add_mul] at h1
  have hL : V3Inv * (V3 * C * V3ᵀ) * V3Invᵀ = C := by
    calc V3Inv * (V3 * C * V3ᵀ) * V3Invᵀ
        = (V3Inv * V3) * C * (V3ᵀ * V3Invᵀ) := by simp [Matrix.mul_assoc]
      _ = 1 * C * 1 := by rw [V3Inv_mul_V3, V3_transpose_mul_V3Inv_transpose]
      _ = C := by simp
  have hR : V3Inv * (W3 * Matrix.diagonal d * W3ᵀ) * V3Invᵀ =
      W3 * Matrix.diagonal d * W3ᵀ := by
    calc V3Inv * (W3 * Matrix.diagonal d * W3ᵀ) * V3Invᵀ
        = (V3Inv * W3) * Matrix.diagonal d * (W3ᵀ * V3Invᵀ) := by simp [Matrix.mul_assoc]
      _ = (-W3) * Matrix.diagonal d * (-W3ᵀ) := by
          rw [V3Inv_mul_W3, W3_transpose_mul_V3Inv_transpose]
      _ = W3 * Matrix.diagonal d * W3ᵀ := by simp
  rw [hL, hR] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- Exact `3 × 3` diagonal contradiction from Section 8: if `C` has zero diagonal and
    `d_i ∈ {-1, 1}`, then `V C Vᵀ + W D Wᵀ = 0` is impossible. -/
theorem three_by_three_impossibility (C : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (hdiagC : ∀ a : Fin 3, C a a = 0)
    (hd : ∀ i : Fin 3, d i = 1 ∨ d i = -1)
    (heq : V3 * C * V3ᵀ + W3 * Matrix.diagonal d * W3ᵀ = 0) : False := by
  have hC := matrix_eq_implies_C_eq_neg_WDWt C d heq
  have h0 : -(W3 * Matrix.diagonal d * W3ᵀ) 0 0 = 0 := by
    have := congr_fun (congr_fun hC 0) 0
    simpa [hdiagC 0] using this.symm
  have h1 : -(W3 * Matrix.diagonal d * W3ᵀ) 1 1 = 0 := by
    have := congr_fun (congr_fun hC 1) 1
    simpa [hdiagC 1] using this.symm
  have h2 : -(W3 * Matrix.diagonal d * W3ᵀ) 2 2 = 0 := by
    have := congr_fun (congr_fun hC 2) 2
    simpa [hdiagC 2] using this.symm
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Fin.sum_univ_three, W3] at h0 h1 h2
  simp at h0 h1 h2
  have hd0 : d 0 = 0 := by linarith
  rcases hd 0 with hpos | hneg <;> linarith

/-! ## 3. Exact even-partition arithmetic bound `∏ (aᵢ + 1) ≤ 3^(k/2) < 2^(k-1) + 1` -/

theorem two_mul_add_one_le_three_pow (j : ℕ) (hj : 1 ≤ j) : 2 * j + 1 ≤ 3 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    calc 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      _ ≤ 3 ^ m + 2 * 3 ^ m := by omega
      _ = 3 ^ (m + 1) := by ring

private lemma list_sum_even : ∀ l : List ℕ, (∀ a ∈ l, Even a) → Even l.sum
  | [], _ => ⟨0, rfl⟩
  | a :: l, h => by
    have ha : Even a := h a (by simp)
    have hl : Even l.sum := list_sum_even l (fun b hb => h b (by simp [hb]))
    simpa [List.sum_cons] using ha.add hl

theorem even_partition_prod_le_three_pow :
    ∀ (parts : List ℕ), (∀ a ∈ parts, Even a ∧ 0 < a) →
      (parts.map (· + 1)).prod ≤ 3 ^ (parts.sum / 2)
  | [], _ => by simp
  | a :: l, h => by
    have ha : Even a ∧ 0 < a := h a (by simp)
    have hl : ∀ b ∈ l, Even b ∧ 0 < b := fun b hb => h b (by simp [hb])
    have ih := even_partition_prod_le_three_pow l hl
    rcases ha.1 with ⟨j, rfl⟩
    have hj : 1 ≤ j := by omega
    have hlsum : Even l.sum := list_sum_even l (fun b hb => (hl b hb).1)
    rcases hlsum with ⟨s, hs⟩
    have hdiv : (j + j + l.sum) / 2 = j + s := by omega
    have hldiv : l.sum / 2 = s := by omega
    rw [List.map_cons, List.prod_cons, List.sum_cons, hdiv, pow_add]
    rw [hldiv] at ih
    have hj_bound : j + j + 1 ≤ 3 ^ j := by
      have := two_mul_add_one_le_three_pow j hj
      omega
    exact Nat.mul_le_mul hj_bound ih

theorem three_pow_lt_two_pow_add_one (m : ℕ) (hm : 3 ≤ m) :
    3 ^ m < 2 ^ (2 * m - 1) + 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hle : 3 ^ n ≤ 2 ^ (2 * n - 1) := by omega
    have hpos : 0 < 2 ^ (2 * n - 1) := Nat.two_pow_pos (2 * n - 1)
    have hexp : 2 * (n + 1) - 1 = (2 * n - 1) + 2 := by omega
    have h3 : 3 ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
    have h4 : 2 ^ (2 * n - 1 + 2) = 2 ^ (2 * n - 1) * 4 := by rw [pow_add]; norm_num
    rw [hexp, h3, h4]
    omega

/-- For every even `k ≥ 6`, any partition of `k` into positive even parts has
    `∏ᵢ (aᵢ + 1) < 2^(k - 1) + 1`. -/
theorem even_k_ge_six_prod_lt {k : ℕ} (heven : Even k) (hk : 6 ≤ k)
    (parts : List ℕ) (hparts : ∀ a ∈ parts, Even a ∧ 0 < a) (hsum : parts.sum = k) :
    (parts.map (· + 1)).prod < 2 ^ (k - 1) + 1 := by
  rcases heven with ⟨m, rfl⟩
  have hm : 3 ≤ m := by omega
  have h1 := even_partition_prod_le_three_pow parts hparts
  rw [hsum] at h1
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv] at h1
  have h2 := three_pow_lt_two_pow_add_one m hm
  have h2m : m + m = 2 * m := by omega
  rw [h2m]
  exact lt_of_le_of_lt h1 h2

/-- At `k = 4`, reaching `9` top-weight words forces the unique partition `[2, 2]`. -/
theorem k4_unique_partition (parts : List ℕ)
    (heven : ∀ a ∈ parts, Even a ∧ 0 < a)
    (hsum : parts.sum = 4)
    (hprod : 9 ≤ (parts.map (· + 1)).prod) :
    parts = [2, 2] := by
  match parts with
  | [] => simp at hsum
  | [a] =>
    simp at hsum hprod
    omega
  | [a, b] =>
    have ha := heven a (by simp)
    have hb := heven b (by simp)
    rcases ha.1 with ⟨ja, rfl⟩
    rcases hb.1 with ⟨jb, rfl⟩
    simp at hsum hprod
    have hja : ja = 1 := by omega
    have hjb : jb = 1 := by omega
    subst hja; subst hjb; rfl
  | a :: b :: c :: rest =>
    have ha := heven a (by simp)
    have hb := heven b (by simp)
    have hc := heven c (by simp)
    rcases ha.1 with ⟨ja, rfl⟩
    rcases hb.1 with ⟨jb, rfl⟩
    rcases hc.1 with ⟨jc, rfl⟩
    simp [List.sum_cons] at hsum
    omega

/-! ## 4. Explicit 6-clause distinct-support unsatisfiable 2-CNF witness (`m̃₂'(2) ≤ 6`) -/

def cnfEdge0 : Edge 5 := {0, 1}
def cnfEdge1 : Edge 5 := {1, 2}
def cnfEdge2 : Edge 5 := {2, 0}
def cnfEdge3 : Edge 5 := {0, 3}
def cnfEdge4 : Edge 5 := {3, 4}
def cnfEdge5 : Edge 5 := {4, 0}

def cnf6Edges : Finset (Edge 5) :=
  {cnfEdge0, cnfEdge1, cnfEdge2, cnfEdge3, cnfEdge4, cnfEdge5}

def cnf6Word (E : Edge 5) : Fin 5 → Bool :=
  if E = cnfEdge0 then fun i => if i = 0 then true else false
  else if E = cnfEdge1 then fun i => if i = 1 then true else false
  else if E = cnfEdge2 then fun _ => true
  else if E = cnfEdge3 then fun _ => false
  else if E = cnfEdge4 then fun i => if i = 3 then true else false
  else fun i => if i = 4 then true else false

lemma cnf6Edges_card : cnf6Edges.card = 6 := by decide

lemma cnf6Edges_uniform : IsUniform 2 cnf6Edges := by
  intro E hE
  simp only [cnf6Edges, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cnf6Word_e0 (i : Fin 5) :
    cnf6Word cnfEdge0 i = if i = 0 then true else false := by
  fin_cases i <;> decide

private lemma cnf6Word_e1 (i : Fin 5) :
    cnf6Word cnfEdge1 i = if i = 1 then true else false := by
  fin_cases i <;> decide

private lemma cnf6Word_e2 (i : Fin 5) : cnf6Word cnfEdge2 i = true := by
  fin_cases i <;> decide

private lemma cnf6Word_e3 (i : Fin 5) : cnf6Word cnfEdge3 i = false := by
  fin_cases i <;> decide

private lemma cnf6Word_e4 (i : Fin 5) :
    cnf6Word cnfEdge4 i = if i = 3 then true else false := by
  fin_cases i <;> decide

private lemma cnf6Word_e5 (i : Fin 5) :
    cnf6Word cnfEdge5 i = if i = 4 then true else false := by
  fin_cases i <;> decide

theorem cnf6_covers : UnaryCovers cnf6Edges cnf6Word := by
  intro x
  cases h0 : x 0
  · -- Case `x 0 = false`: triangle `{0, 3, 4}` yields a violated clause.
    cases h3 : x 3
    · refine ⟨cnfEdge3, by simp [cnf6Edges], fun a ha => ?_⟩
      simp only [cnfEdge3, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [cnf6Word_e3, h0, h3]
    · cases h4 : x 4
      · refine ⟨cnfEdge4, by simp [cnf6Edges], fun a ha => ?_⟩
        simp only [cnfEdge4, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [cnf6Word_e4, h3, h4]
      · refine ⟨cnfEdge5, by simp [cnf6Edges], fun a ha => ?_⟩
        simp only [cnfEdge5, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [cnf6Word_e5, h4, h0]
  · -- Case `x 0 = true`: triangle `{0, 1, 2}` yields a violated clause.
    cases h1 : x 1
    · refine ⟨cnfEdge0, by simp [cnf6Edges], fun a ha => ?_⟩
      simp only [cnfEdge0, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [cnf6Word_e0, h0, h1]
    · cases h2 : x 2
      · refine ⟨cnfEdge1, by simp [cnf6Edges], fun a ha => ?_⟩
        simp only [cnfEdge1, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [cnf6Word_e1, h1, h2]
      · refine ⟨cnfEdge2, by simp [cnf6Edges], fun a ha => ?_⟩
        simp only [cnfEdge2, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [cnf6Word_e2, h2, h0]

theorem cnf6_canUnaryCover : CanUnaryCover 2 6 :=
  ⟨5, cnf6Edges, cnf6Edges_card, cnf6Edges_uniform, cnf6Word, cnf6_covers⟩

theorem mTilde2Prime_two_le_six : mTilde2Prime 2 ≤ 6 :=
  mTilde2Prime_le_of_canCover cnf6_canUnaryCover

end BinaryDPGap.SmallExact
