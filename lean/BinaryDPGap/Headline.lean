module

public import BinaryDPGap.MainTheorems

@[expose] public section

/-!
# The headline statements in the paper's own wording

`MainTheorems` states every bound for an arbitrary number `m` of edges and for the antipodal
completion of a DP-constraint system. This module closes the two remaining gaps to the text:

* `not_colourable_iff`: a hypergraph fails to be 2-DP-colourable (for arbitrary matchings of
  forbidden words) exactly when some antipodal system covers the cube;
* `mTilde2_mem`, `mTilde2Prime_mem`: the two minima exist, so every bound transfers to
  `mTilde2 k` and `mTilde2Prime k` themselves.
-/

open scoped Classical
open Finset

namespace BinaryDPGap.Headline

open BinaryDPGap.MainTheorems BinaryDPGap.FourierReduction

/-! ## 1. General DP-constraints versus antipodal pairs -/

/-- Every edge carries a matching of forbidden words. -/
def IsDPSystem {N : ℕ} (H : Finset (Edge N)) (M : Edge N → Finset (Fin N → Bool)) : Prop :=
  ∀ E ∈ H, IsDPMatching E (M E)

/-- The vertex colouring `x` avoids every forbidden word on every edge. -/
def IsColouring {N : ℕ} (H : Finset (Edge N)) (M : Edge N → Finset (Fin N → Bool))
    (x : Fin N → Bool) : Prop :=
  ∀ E ∈ H, ∀ u ∈ M E, ∃ a ∈ E, x a ≠ u a

/-- `H` is 2-DP-colourable: every system of matchings admits an avoiding colouring. -/
def IsTwoDPColourable {N : ℕ} (H : Finset (Edge N)) : Prop :=
  ∀ M, IsDPSystem H M → ∃ x, IsColouring H M x

theorem not_colourable_iff {N : ℕ} (H : Finset (Edge N)) :
    ¬ IsTwoDPColourable H ↔ ∃ u, AntipodalCovers H u := by
  constructor
  · intro h
    simp only [IsTwoDPColourable, not_forall, not_exists, exists_prop] at h
    obtain ⟨M, hM, hx⟩ := h
    refine ⟨fun E => if h : (M E).Nonempty then h.choose else fun _ => false, ?_⟩
    intro x
    have h1 := hx x
    simp only [IsColouring, not_forall, not_exists, exists_prop, not_and, not_not] at h1
    obtain ⟨E, hE, u, hu, hxu⟩ := h1
    refine ⟨E, hE, ?_⟩
    have hne : (M E).Nonempty := ⟨u, hu⟩
    show ViolatesAntipodal E (if h : (M E).Nonempty then h.choose else fun _ => false) x
    rw [dif_pos hne]
    exact antipodal_completion_strengthens (hM E hE) hne.choose_spec ⟨u, hu, hxu⟩
  · rintro ⟨u, hu⟩ h
    have hM : IsDPSystem H (fun E => {u E, fun a => !(u E a)}) := by
      intro E _ v hv w hw hvw
      obtain ⟨a, _, hvw⟩ := hvw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with hv | hv <;> rcases hw with hw | hw
      · rw [hv, hw]
      · rw [hv, hw] at hvw; simp at hvw
      · rw [hv, hw] at hvw; simp at hvw
      · rw [hv, hw]
    obtain ⟨x, hx⟩ := h _ hM
    obtain ⟨E, hE, hv⟩ := hu x
    rcases hv with hv | hv
    · obtain ⟨a, ha, hne⟩ := hx E hE (u E) (by simp)
      exact hne (hv a ha)
    · obtain ⟨a, ha, hne⟩ := hx E hE (fun a => !(u E a)) (by simp)
      have h2 := hv a ha
      apply hne
      show x a = !(u E a)
      cases hxa : x a <;> cases hua : u E a <;> simp_all

/-- `mTilde2 k` is the minimum number of edges of a `k`-uniform hypergraph without repeated
edges that is not 2-DP-colourable. -/
theorem mTilde2_eq (k : ℕ) :
    mTilde2 k = sInf {m : ℕ | ∃ (N : ℕ) (H : Finset (Edge N)),
      H.card = m ∧ IsUniform k H ∧ ¬ IsTwoDPColourable H} := by
  unfold mTilde2 CanAntipodalCover
  congr 1
  ext m
  simp only [Set.mem_setOf_eq, not_colourable_iff]

/-! ## 2. The minima exist -/

lemma exists_antipodal {k : ℕ} (hk : 1 ≤ k) : ∃ m, CanAntipodalCover k m := by
  refine ⟨_, 2 * k - 1, Finset.univ.powersetCard k, rfl, ?_, fun _ _ => true, ?_⟩
  · intro E hE
    exact (Finset.mem_powersetCard.mp hE).2
  · intro x
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * k - 1)))) (fun a => x a = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rcases lt_or_ge ((Finset.univ.filter fun a => x a = true).card) k with h1 | h1
    · have h2 : k ≤ (Finset.univ.filter fun a => ¬ x a = true).card := by omega
      obtain ⟨E, hE, hc⟩ := Finset.exists_subset_card_eq h2
      exact ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩,
        Or.inr fun a ha => (Finset.mem_filter.mp (hE ha)).2⟩
    · obtain ⟨E, hE, hc⟩ := Finset.exists_subset_card_eq h1
      exact ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩,
        Or.inl fun a ha => (Finset.mem_filter.mp (hE ha)).2⟩

theorem mTilde2_mem {k : ℕ} (hk : 1 ≤ k) : CanAntipodalCover k (mTilde2 k) :=
  Nat.sInf_mem (s := {m : ℕ | CanAntipodalCover k m}) (exists_antipodal hk)

lemma unary_transport {V : Type} [Fintype V] {k : ℕ} (H : Finset (Finset V))
    (hk : ∀ E ∈ H, E.card = k) (u : Finset V → V → Bool)
    (hu : ∀ x : V → Bool, ∃ E ∈ H, ∀ a ∈ E, x a = u E a) : ∃ m, CanUnaryCover k m := by
  let e := Fintype.equivFin V
  refine ⟨_, Fintype.card V, H.image fun E => E.map e.toEmbedding, rfl, ?_,
    fun E a => u (E.map e.symm.toEmbedding) (e.symm a), ?_⟩
  · intro E hE
    obtain ⟨E0, hE0, rfl⟩ := Finset.mem_image.mp hE
    rw [Finset.card_map]
    exact hk E0 hE0
  · intro x
    obtain ⟨E, hE, h⟩ := hu fun a => x (e a)
    refine ⟨E.map e.toEmbedding, Finset.mem_image_of_mem _ hE, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    have h1 : (E.map e.toEmbedding).map e.symm.toEmbedding = E := by
      ext c; simp
    show x (e b) = u ((E.map e.toEmbedding).map e.symm.toEmbedding) (e.symm (e b))
    rw [h1, Equiv.symm_apply_apply]
    exact h b hb

/-- Two disjoint copies of the variables and one fresh variable. -/
abbrev Dbl (N : ℕ) := Option (Fin N ⊕ Fin N)

def copyL {N : ℕ} (E : Finset (Fin N)) : Finset (Dbl N) :=
  insert none (E.image fun i => some (Sum.inl i))

def copyR {N : ℕ} (E : Finset (Fin N)) : Finset (Dbl N) :=
  insert none (E.image fun i => some (Sum.inr i))

def pullL {N : ℕ} (E : Finset (Dbl N)) : Finset (Fin N) :=
  Finset.univ.filter fun i => some (Sum.inl i) ∈ E

def pullR {N : ℕ} (E : Finset (Dbl N)) : Finset (Fin N) :=
  Finset.univ.filter fun i => some (Sum.inr i) ∈ E

noncomputable def dblWord {N : ℕ} (u : Finset (Fin N) → Fin N → Bool) (E : Finset (Dbl N)) :
    Dbl N → Bool
  | none => decide (pullL E).Nonempty
  | some (Sum.inl i) => u (pullL E) i
  | some (Sum.inr i) => u (pullR E) i

lemma pullL_copyL {N : ℕ} (E : Finset (Fin N)) : pullL (copyL E) = E := by
  ext i; simp [pullL, copyL]

lemma pullL_copyR {N : ℕ} (E : Finset (Fin N)) : pullL (copyR E) = ∅ := by
  ext i; simp [pullL, copyR]

lemma pullR_copyR {N : ℕ} (E : Finset (Fin N)) : pullR (copyR E) = E := by
  ext i; simp [pullR, copyR]

lemma card_copyL {N : ℕ} (E : Finset (Fin N)) : (copyL E).card = E.card + 1 := by
  unfold copyL
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective]
  intro a b h
  simpa using h

lemma card_copyR {N : ℕ} (E : Finset (Fin N)) : (copyR E).card = E.card + 1 := by
  unfold copyR
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective]
  intro a b h
  simpa using h

lemma unary_succ {k : ℕ} (hk : 1 ≤ k) (h : ∃ m, CanUnaryCover k m) :
    ∃ m, CanUnaryCover (k + 1) m := by
  obtain ⟨m, N, H, _, hunif, u, hu⟩ := h
  apply unary_transport (V := Dbl N) (H.image copyL ∪ H.image copyR) ?_ (dblWord u) ?_
  · intro E hE
    rcases Finset.mem_union.mp hE with h | h
    · obtain ⟨E0, hE0, rfl⟩ := Finset.mem_image.mp h
      rw [card_copyL, hunif E0 hE0]
    · obtain ⟨E0, hE0, rfl⟩ := Finset.mem_image.mp h
      rw [card_copyR, hunif E0 hE0]
  · intro x
    cases hx : x none with
    | true =>
      obtain ⟨E, hE, hv⟩ := hu fun i => x (some (Sum.inl i))
      refine ⟨copyL E, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hE), ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · have hne : E.Nonempty := Finset.card_pos.mp (by rw [hunif E hE]; omega)
        show x none = decide (pullL (copyL E)).Nonempty
        rw [hx, pullL_copyL]
        exact (decide_eq_true hne).symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        show x (some (Sum.inl i)) = u (pullL (copyL E)) i
        rw [pullL_copyL]
        exact hv i hi
    | false =>
      obtain ⟨E, hE, hv⟩ := hu fun i => x (some (Sum.inr i))
      refine ⟨copyR E, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hE), ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · show x none = decide (pullL (copyR E)).Nonempty
        rw [hx, pullL_copyR]
        exact (decide_eq_false Finset.not_nonempty_empty).symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        show x (some (Sum.inr i)) = u (pullR (copyR E)) i
        rw [pullR_copyR]
        exact hv i hi

lemma exists_unary {k : ℕ} (hk : 2 ≤ k) : ∃ m, CanUnaryCover k m := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨6, SmallExact.cnf6_canUnaryCover⟩
  | succ n hn ih => exact unary_succ (by omega) ih

theorem mTilde2Prime_mem {k : ℕ} (hk : 2 ≤ k) : CanUnaryCover k (mTilde2Prime k) :=
  Nat.sInf_mem (s := {m : ℕ | CanUnaryCover k m}) (exists_unary hk)

/-! ## 3. Bounds on the minima -/

lemma cube_root_le {C k s : ℝ} (hC : 0 < C) (hk : 0 ≤ k) (hs : 0 ≤ s) (h : k ≤ C * s ^ 3) :
    C⁻¹ ^ (1 / 3 : ℝ) * k ^ (1 / 3 : ℝ) ≤ s := by
  rw [← Real.mul_rpow (inv_nonneg.mpr hC.le) hk]
  have h1 : C⁻¹ * k ≤ s ^ 3 := by rwa [inv_mul_le_iff₀ hC]
  calc (C⁻¹ * k) ^ (1 / 3 : ℝ) ≤ (s ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hC.le) hk) h1 (by norm_num)
    _ = s := by
        rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs]
        norm_num

/-- **Abstract, DP-colouring (Track B):** `m̃₂(k) ≥ 2^(k-1) + max {2, c k^(1/3)}` for every
even `k ≥ 4`. -/
theorem mTilde2_cubic_gap (hPFR : PFRChar2) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 4 ≤ k → Even k →
      (2 : ℝ) ^ (k - 1) + max 2 (c * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ (mTilde2 k : ℝ) := by
  obtain ⟨C, hC, h⟩ := theorem1_dp_cubic_gap hPFR
  refine ⟨C⁻¹ ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos (inv_pos.mpr hC) _, ?_⟩
  intro k hk heven
  have hmem := mTilde2_mem (k := k) (by omega)
  obtain ⟨hlt, hcub⟩ := h (by omega) heven hmem
  have h2 := theorem7_dp_excess_ge_two heven hk hmem
  have h2r : (2 : ℝ) ^ (k - 1) + 2 ≤ (mTilde2 k : ℝ) := by exact_mod_cast h2
  have h3 := cube_root_le hC (Nat.cast_nonneg k) (Nat.cast_nonneg _) hcub
  rw [Nat.cast_sub hlt.le] at h3
  push_cast at h3
  rcases max_cases 2 (C⁻¹ ^ (1 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rw [h4] <;> linarith

/-- **Abstract, distinct-support CNF (Track B):** `m̃₂'(k) ≥ 2^k + max {2, c k^(1/3)}` for
every `k ≥ 2`. -/
theorem mTilde2Prime_cubic_gap (hPFR : PFRChar2) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
      (2 : ℝ) ^ k + max 2 (c * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ (mTilde2Prime k : ℝ) := by
  obtain ⟨C, hC, h⟩ := corollary8_cnf_cubic_gap hPFR
  refine ⟨C⁻¹ ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos (inv_pos.mpr hC) _, ?_⟩
  intro k hk
  obtain ⟨h2, hcub⟩ := h hk (mTilde2Prime_mem hk)
  have h2r : (2 : ℝ) ^ k + 2 ≤ (mTilde2Prime k : ℝ) := by exact_mod_cast h2
  have h3 := cube_root_le hC (Nat.cast_nonneg k) (Nat.cast_nonneg _) hcub
  rw [Nat.cast_sub (by omega : 2 ^ k ≤ mTilde2Prime k)] at h3
  push_cast at h3
  rcases max_cases 2 (C⁻¹ ^ (1 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rw [h4] <;> linarith

/-- **Theorem 6, quantitative form (Track A, no PFR):** `m̃₂(k) ≥ 2^(k-1) + max {2, c log k}`
for every even `k ≥ 4`. -/
theorem mTilde2_log_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 4 ≤ k → Even k →
      (2 : ℝ) ^ (k - 1) + max 2 (c * Real.log k) ≤ (mTilde2 k : ℝ) := by
  obtain ⟨C, hC, h⟩ := theorem6_elementary_fourier_log_gap
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro k hk heven
  have hmem := mTilde2_mem (k := k) (by omega)
  have h2 := theorem7_dp_excess_ge_two heven hk hmem
  have h2r : (2 : ℝ) ^ (k - 1) + 2 ≤ (mTilde2 k : ℝ) := by exact_mod_cast h2
  obtain ⟨N, H, hcard, hunif, u, hc⟩ := hmem
  obtain ⟨f, hint, hpd, hball, hf0, _, _, htop, _⟩ :=
    antipodal_fourier_reduction (by omega : 2 ≤ k) heven H hcard hunif u hc
  have hs : 1 ≤ mTilde2 k - 2 ^ (k - 1) := by omega
  have hcast : ((mTilde2 k - 2 ^ (k - 1) : ℕ) : ℝ) = (mTilde2 k : ℝ) - 2 ^ (k - 1) := by
    rw [Nat.cast_sub (by omega : 2 ^ (k - 1) ≤ mTilde2 k)]
    push_cast; rfl
  have h3 := h hs f hint hpd hball (by rw [hcast]; exact hf0) (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h4 : Real.log k ≤ C * ((mTilde2 k - 2 ^ (k - 1) : ℕ) : ℝ) :=
    (Real.log_le_iff_le_exp hkpos).mpr h3
  have h5 : C⁻¹ * Real.log k ≤ (mTilde2 k : ℝ) - 2 ^ (k - 1) := by
    rw [inv_mul_le_iff₀ hC, ← hcast]; exact h4
  rcases max_cases 2 (C⁻¹ * Real.log k) with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h6] <;> linarith

/-- **Bernshteyn–Kostochka conjecture and Problem 1.19 (iii) (Track A, no PFR):** the excess
`m̃₂(k) - 2^(k-1)` tends to infinity along even `k`. -/
theorem mTilde2_divergence :
    ∀ M : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Even k → 2 ^ (k - 1) + M ≤ mTilde2 k := by
  intro M
  obtain ⟨k₀, h⟩ := theorem6_elementary_dp_divergence M
  refine ⟨max 1 k₀, fun k hk heven => ?_⟩
  exact h (le_trans (le_max_right _ _) hk) heven
    (mTilde2_mem (le_trans (le_max_left _ _) hk))

end BinaryDPGap.Headline
