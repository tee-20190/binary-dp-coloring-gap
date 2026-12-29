module

public import BinaryDPGap.Definitions
public import BinaryDPGap.SmallExact
public import BinaryDPGap.CubeTools
public import BinaryDPGap.SignArray

@[expose] public section

/-!
# Section 2 & Section 8 Fourier Reduction

Formalizes the Fourier reduction from non-2-DP-colourable hypergraphs (Section 2)
and unsatisfiable distinct-support `k`-CNFs (Corollary 8) to integer-valued positive
definite functions on the Hamming ball `B_k`, together with the unit-excess (`s = 1`)
classification establishing:
  * `antipodal_cover_ge_add_two`: `m ≥ 2^(k-1) + 2` for every even `k ≥ 4`,
  * `unary_cover_ge_add_two`: `m ≥ 2^k + 2` for every `k ≥ 2`,
wiring directly to the 0-`sorry` exact proofs in `BinaryDPGap.SmallExact`.

Zero custom `axiom`s, zero `native_decide`, zero `admit`.
-/

open scoped BigOperators Classical
open Finset Matrix

namespace BinaryDPGap.FourierReduction

open BinaryDPGap.CubeTools

/-! ## 1. Basic Fourier identities on `F₂^N` -/

theorem fourier_eval_zero {N : ℕ} (g : Cube N → ℝ) :
    fourier g 0 = (2 : ℝ)⁻¹ ^ N * ∑ x : Cube N, g x := by
  simp [fourier, chi_zero_right]

theorem sum_chi_eq {N : ℕ} (y : Cube N) :
    ∑ x : Cube N, chi x y = if y = 0 then (2 : ℝ) ^ N else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [chi_zero_right, Fintype.card_pi, ZMod.card]
  · -- Pick a coordinate `i₀` where `y i₀ ≠ 0`; adding `e_{i₀}` negates every term.
    rw [if_neg hy]
    have hex : ∃ i₀ : Fin N, y i₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    let e : Cube N := fun i => if i = i₀ then 1 else 0
    have hdot : dotMod2 e y = 1 := by
      have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      have h1 : y i₀ = 1 := h2 (y i₀) hi₀
      simp [dotMod2, e, h1]
    have hchi_e : chi e y = -1 := by
      simp [chi, hdot]
    have hshift : ∑ x : Cube N, chi (x + e) y = ∑ x : Cube N, chi x y := by
      exact Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)
    have hneg : ∑ x : Cube N, chi (x + e) y = -(∑ x : Cube N, chi x y) := by
      calc ∑ x : Cube N, chi (x + e) y
          = ∑ x : Cube N, chi x y * chi e y := by
            apply Finset.sum_congr rfl; intro x _; exact chi_add_left x e y
        _ = ∑ x : Cube N, -(chi x y) := by
            apply Finset.sum_congr rfl; intro x _; rw [hchi_e]; ring
        _ = -(∑ x : Cube N, chi x y) := by rw [Finset.sum_neg_distrib]
    linarith

theorem fourier_inversion {N : ℕ} (f : Cube N → ℝ) (x : Cube N) :
    ∑ y : Cube N, fourier f y * chi x y = f x := by
  unfold fourier
  have h1 : ∑ y : Cube N, ((2 : ℝ)⁻¹ ^ N * ∑ z : Cube N, f z * chi z y) * chi x y =
      (2 : ℝ)⁻¹ ^ N * ∑ z : Cube N, f z * ∑ y : Cube N, chi (z + x) y := by
    calc ∑ y : Cube N, ((2 : ℝ)⁻¹ ^ N * ∑ z : Cube N, f z * chi z y) * chi x y
        = ∑ y : Cube N, (2 : ℝ)⁻¹ ^ N * ∑ z : Cube N, f z * (chi z y * chi x y) := by
          apply Finset.sum_congr rfl; intro y _
          rw [mul_assoc, Finset.sum_mul]
          congr 1; apply Finset.sum_congr rfl; intro z _; ring
      _ = (2 : ℝ)⁻¹ ^ N * ∑ y : Cube N, ∑ z : Cube N, f z * chi (z + x) y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          congr 1; apply Finset.sum_congr rfl; intro z _
          rw [chi_add_left]
      _ = (2 : ℝ)⁻¹ ^ N * ∑ z : Cube N, ∑ y : Cube N, f z * chi (z + x) y := by
          rw [Finset.sum_comm]
      _ = (2 : ℝ)⁻¹ ^ N * ∑ z : Cube N, f z * ∑ y : Cube N, chi (z + x) y := by
          congr 1; apply Finset.sum_congr rfl; intro z _; rw [← Finset.mul_sum]
  rw [h1]
  have hsum : ∑ z : Cube N, f z * ∑ y : Cube N, chi (z + x) y = f x * (2 : ℝ) ^ N := by
    have hinner : ∀ z : Cube N, ∑ y : Cube N, chi (z + x) y = if z = x then (2 : ℝ) ^ N else 0 := by
      intro z
      have hcomm : ∑ y : Cube N, chi (z + x) y = ∑ y : Cube N, chi y (z + x) := by
        apply Finset.sum_congr rfl; intro y _; exact chi_comm _ _
      rw [hcomm, sum_chi_eq]
      have hiff : z + x = 0 ↔ z = x := by
        have h2 : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
        constructor
        · intro hz
          ext i
          exact (h2 (z i) (x i)).mp (congr_fun hz i)
        · intro hz
          subst hz
          ext i
          exact (h2 (z i) (z i)).mpr rfl
      simp [hiff]
    simp [hinner]
  rw [hsum]
  have hpow : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
    rw [← mul_pow]
    norm_num
  calc (2 : ℝ)⁻¹ ^ N * (f x * (2 : ℝ) ^ N)
      = f x * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N) := by ring
    _ = f x := by rw [hpow, mul_one]

theorem spectralNorm_eq_eval_zero_of_posDef {N : ℕ} {f : Cube N → ℝ} (hpd : IsPosDef f) :
    spectralNorm f = f 0 := by
  unfold spectralNorm
  have habs : ∀ γ : Cube N, |fourier f γ| = fourier f γ := fun γ => abs_of_nonneg (hpd γ)
  simp_rw [habs]
  have hinv := fourier_inversion f 0
  simpa [chi_zero_left] using hinv

theorem posDef_eval_zero_pos_of_ne_zero {N : ℕ} {f : Cube N → ℝ}
    (hpd : IsPosDef f) {x₀ : Cube N} (hne : f x₀ ≠ 0) : 0 < f 0 := by
  have hle : |f x₀| ≤ f 0 := by
    rw [← fourier_inversion f x₀, ← spectralNorm_eq_eval_zero_of_posDef hpd]
    unfold spectralNorm
    calc |∑ y : Cube N, fourier f y * chi x₀ y|
        ≤ ∑ y : Cube N, |fourier f y * chi x₀ y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Cube N, |fourier f y| := by
          apply Finset.sum_congr rfl; intro y _
          rw [abs_mul, chi_abs, mul_one]
  exact lt_of_lt_of_le (abs_pos.mpr hne) hle

/-! ## 2. Section 2 Fourier reduction (antipodal DP & unary `k`-CNF) -/

/-- Explicit form of the Section 2 reduction for antipodal covers. -/
theorem dpF_antipodal_posDef {N k : ℕ} (hk : 2 ≤ k)
    (H : Finset (Edge N)) (hunif : IsUniform k H)
    (u : Edge N → Fin N → Bool) (hcov : AntipodalCovers H u) :
    IsPosDef (dpF H (fun E => b2v (u E)) (fun y => Even (hammingWeight y))
      ((2 ^ (k - 1) : ℕ) : ℝ)) := by
  apply dpF_posDef
  intro x
  obtain ⟨E, hE, hviol⟩ := hcov (v2b x)
  have hkk : (2 : ℝ) ^ k / 2 = 2 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hnn : ∀ F ∈ H, 0 ≤ ∑ y : Cube N,
      edgeTerm (fun y => Even (hammingWeight y)) F (b2v (u F)) y * chi y x := by
    intro F _
    rw [sum_antipodal_edge]
    have hp : (0 : ℝ) ≤ 2 ^ F.card := by positivity
    split_ifs <;> linarith
  refine le_trans ?_ (Finset.single_le_sum hnn hE)
  rw [sum_antipodal_edge, hunif E hE]
  push_cast
  rw [← hkk]
  have hp : (0 : ℝ) ≤ 2 ^ k := by positivity
  rcases hviol with h | h
  · have h0 : ∀ i ∈ E, (b2v (u E) + x) i = 0 := fun i hi => b2v_add_eq_zero (h i hi)
    rw [if_pos h0]
    split_ifs <;> linarith
  · have h0 : ∀ i ∈ E, (b2v (u E) + x + (fun _ => 1 : Cube N)) i = 0 :=
      fun i hi => b2v_add_add_one_eq_zero (h i hi)
    rw [if_pos h0]
    split_ifs <;> linarith

/-- Explicit form of the reduction for distinct-support clauses. -/
theorem dpF_unary_posDef {N k : ℕ}
    (H : Finset (Edge N)) (hunif : IsUniform k H)
    (u : Edge N → Fin N → Bool) (hcov : UnaryCovers H u) :
    IsPosDef (dpF H (fun E => b2v (u E)) (fun _ => True) ((2 ^ k : ℕ) : ℝ)) := by
  apply dpF_posDef
  intro x
  obtain ⟨E, hE, hviol⟩ := hcov (v2b x)
  have hnn : ∀ F ∈ H, 0 ≤ ∑ y : Cube N,
      edgeTerm (fun _ => True) F (b2v (u F)) y * chi y x := by
    intro F _
    rw [sum_unary_edge]
    split_ifs <;> positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hE)
  rw [sum_unary_edge, hunif E hE]
  have h0 : ∀ i ∈ E, (b2v (u E) + x) i = 0 := fun i hi => b2v_add_eq_zero (hviol i hi)
  rw [if_pos h0]
  push_cast
  exact le_rfl

/-- Positivity forces strict excess whenever the top layer is nonempty. -/
theorem lt_of_posDef_top {N k m c : ℕ} {f : Cube N → ℝ} (hpd : IsPosDef f)
    (hf0 : f 0 = (m : ℝ) - (c : ℝ)) (hc : 0 < c) (hcm : c ≤ m)
    (htop : (topSupport k f).card = m) : c < m := by
  have hne : (topSupport k f).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have hpos := posDef_eval_zero_pos_of_ne_zero hpd (Finset.mem_filter.mp hx).2
  rw [hf0] at hpos
  have : (c : ℝ) < m := by linarith
  exact_mod_cast this

theorem le_of_posDef {N m c : ℕ} {f : Cube N → ℝ} (hpd : IsPosDef f)
    (hf0 : f 0 = (m : ℝ) - (c : ℝ)) : c ≤ m := by
  have h : 0 ≤ f 0 := by
    rw [← spectralNorm_eq_eval_zero_of_posDef hpd]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [hf0] at h
  have : (c : ℝ) ≤ m := by linarith
  exact_mod_cast this

/-- On the top layer the function takes values `±1`. -/
theorem dpF_top_abs {N k c : ℕ} {H : Finset (Edge N)} {v : Edge N → Cube N}
    {P : Cube N → Prop} (hk : 0 < k) (hunif : IsUniform k H)
    (hPk : ∀ y : Cube N, hammingWeight y = k → P y) :
    ∀ x ∈ topSupport k (dpF H v P (c : ℝ)), |dpF H v P (c : ℝ) x| = 1 := by
  intro x hx
  have hxH := (dpF_topSupport_iff hk hunif hPk).mp hx
  have hw : hammingWeight x = k := by rw [← card_supp]; exact hunif _ hxH
  rw [dpF_top hk hunif hw (hPk x hw), if_pos hxH, chi_abs]

/-- Section 2 reduction for antipodal DP covers at even uniformity `k ≥ 2`:
    defining `g(x) = 2^(k-1)(V(x) - 1) ≥ 0` and `f = ĝ` gives an integer-valued
    positive definite function supported on `B_k`, vanishing at odd weights, with
    `f(0) = m - 2^(k-1) ≥ 1` and exactly `m` nonzero entries (all `±1`) on layer `k`. -/
theorem antipodal_fourier_reduction {N k m : ℕ} (hk : 2 ≤ k) (heven : Even k)
    (H : Finset (Edge N)) (hcard : H.card = m) (hunif : IsUniform k H)
    (u : Edge N → Fin N → Bool) (hcov : AntipodalCovers H u) :
    ∃ f : Cube N → ℝ,
      IsIntValued f ∧
      IsPosDef f ∧
      SupportedOnBall k f ∧
      f 0 = (m : ℝ) - (2 : ℝ) ^ (k - 1) ∧
      2 ^ (k - 1) < m ∧
      (∀ x : Cube N, f x ≠ 0 → Even (hammingWeight x)) ∧
      (topSupport k f).card = m ∧
      (∀ x ∈ topSupport k f, |f x| = 1) := by
  have hk0 : 0 < k := by omega
  have hP0 : Even (hammingWeight (0 : Cube N)) := by rw [hammingWeight_zero]; exact ⟨0, rfl⟩
  have hPk : ∀ y : Cube N, hammingWeight y = k → Even (hammingWeight y) := by
    intro y hy; rw [hy]; exact heven
  have hpd := dpF_antipodal_posDef hk H hunif u hcov
  have hf0 := dpF_zero (H := H) (v := fun E => b2v (u E)) (c := 2 ^ (k - 1))
    (P := fun y => Even (hammingWeight y)) hcard hP0
  have htop := dpF_topSupport_card (H := H) (v := fun E => b2v (u E)) (c := 2 ^ (k - 1))
    (P := fun y => Even (hammingWeight y)) hk0 hcard hunif hPk
  refine ⟨_, dpF_isInt, hpd, dpF_supported hunif, ?_,
    lt_of_posDef_top hpd hf0 (by positivity) (le_of_posDef hpd hf0) htop,
    fun x hx => dpF_ne_zero_imp (P := fun y => Even (hammingWeight y)) hP0 hx, htop,
    dpF_top_abs hk0 hunif hPk⟩
  rw [hf0]; push_cast; rfl

/-- Corollary 8 reduction for distinct-support unsatisfiable Boolean `k`-CNFs (`k ≥ 2`,
    either parity): scaling `V(x) - 1` by `2^k` gives an integer-valued positive definite
    function supported on `B_k` with `f(0) = m - 2^k ≥ 1` and `m` nonzero entries (`±1`)
    on layer `k`. -/
theorem unary_fourier_reduction {N k m : ℕ} (hk : 2 ≤ k)
    (H : Finset (Edge N)) (hcard : H.card = m) (hunif : IsUniform k H)
    (u : Edge N → Fin N → Bool) (hcov : UnaryCovers H u) :
    ∃ f : Cube N → ℝ,
      IsIntValued f ∧
      IsPosDef f ∧
      SupportedOnBall k f ∧
      f 0 = (m : ℝ) - (2 : ℝ) ^ k ∧
      2 ^ k < m ∧
      (topSupport k f).card = m ∧
      (∀ x ∈ topSupport k f, |f x| = 1) := by
  have hk0 : 0 < k := by omega
  have hPk : ∀ y : Cube N, hammingWeight y = k → True := fun _ _ => trivial
  have hpd := dpF_unary_posDef H hunif u hcov
  have hf0 := dpF_zero (H := H) (v := fun E => b2v (u E)) (c := 2 ^ k)
    (P := fun _ => True) hcard trivial
  have htop := dpF_topSupport_card (H := H) (v := fun E => b2v (u E)) (c := 2 ^ k)
    (P := fun _ => True) hk0 hcard hunif hPk
  refine ⟨_, dpF_isInt, hpd, dpF_supported hunif, ?_,
    lt_of_posDef_top hpd hf0 (by positivity) (le_of_posDef hpd hf0) htop, htop,
    dpF_top_abs hk0 hunif hPk⟩
  rw [hf0]; push_cast; rfl

/-! ## 3. Section 8 unit-excess (`s = 1`) classification -/

/-- If `f : F₂^N → ℤ` is positive definite with `f(0) = 1`, then `supp f` is a linear
    subspace `H ≤ F₂^N` and `f(x) = (-1)^{x · y₀}` on `H` for some `y₀ ∈ F₂^N`. -/
theorem unit_excess_supp_is_subspace {N : ℕ} {f : Cube N → ℝ}
    (hint : IsIntValued f) (hpd : IsPosDef f) (hf0 : f 0 = 1) :
    ∃ (H : Submodule (ZMod 2) (Cube N)) (y₀ : Cube N),
      ∀ x : Cube N, f x = if x ∈ H then chi x y₀ else 0 := by
  have hsum : ∑ y : Cube N, fourier f y = 1 := by
    have h := fourier_inversion f 0
    simp only [chi_zero_left, mul_one] at h
    rw [h, hf0]
  have hex : ∃ y₀, fourier f y₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    simp [hall] at hsum
  obtain ⟨y₀, hy₀⟩ := hex
  let H : Submodule (ZMod 2) (Cube N) :=
    { carrier := {x | ∀ y, fourier f y ≠ 0 → chi x y = chi x y₀}
      zero_mem' := by intro y _; rw [chi_zero_left, chi_zero_left]
      add_mem' := by
        intro a b ha hb y hy
        rw [chi_add_left, chi_add_left, ha y hy, hb y hy]
      smul_mem' := by
        intro c x hx
        rcases zmod2_cases c with rfl | rfl
        · intro y _; rw [zero_smul, chi_zero_left, chi_zero_left]
        · rw [one_smul]; exact hx }
  refine ⟨H, y₀, ?_⟩
  intro x
  by_cases hx : x ∈ H
  · rw [if_pos hx, ← fourier_inversion f x]
    have hx' : ∀ y, fourier f y ≠ 0 → chi x y = chi x y₀ := hx
    have h1 : ∀ y ∈ (Finset.univ : Finset (Cube N)),
        fourier f y * chi x y = fourier f y * chi x y₀ := by
      intro y _
      by_cases h0 : fourier f y = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [hx' y h0]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hsum, one_mul]
  · rw [if_neg hx]
    have hx' : ¬ ∀ y, fourier f y ≠ 0 → chi x y = chi x y₀ := hx
    push_neg at hx'
    obtain ⟨y₁, hy₁, hne⟩ := hx'
    have hstrict : ∀ (a : ℝ) (y : Cube N), (a = 1 ∨ a = -1) → fourier f y ≠ 0 →
        chi x y = -a → 0 < 1 - a * f x := by
      intro a y ha hy hchi
      have h1 : 1 - a * f x = ∑ z : Cube N, fourier f z * (1 - a * chi x z) := by
        have h2 : ∑ z : Cube N, fourier f z * (1 - a * chi x z) =
            ∑ z : Cube N, fourier f z - a * ∑ z : Cube N, fourier f z * chi x z := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro z _; ring
        rw [h2, hsum, fourier_inversion]
      rw [h1]
      apply Finset.sum_pos'
      · intro z _
        apply mul_nonneg (hpd z)
        rcases ha with rfl | rfl <;> rcases chi_cases x z with h | h <;> rw [h] <;> norm_num
      · refine ⟨y, Finset.mem_univ _, ?_⟩
        apply mul_pos (lt_of_le_of_ne (hpd y) (Ne.symm hy))
        rw [hchi]
        rcases ha with rfl | rfl <;> norm_num
    have hboth : 0 < 1 - f x ∧ 0 < 1 + f x := by
      rcases chi_cases x y₀ with h0 | h0 <;> rcases chi_cases x y₁ with h1 | h1
      · exact absurd (h1.trans h0.symm) hne
      · have a1 := hstrict 1 y₁ (Or.inl rfl) hy₁ h1
        have a2 := hstrict (-1) y₀ (Or.inr rfl) hy₀ (by rw [h0]; norm_num)
        constructor <;> linarith
      · have a1 := hstrict 1 y₀ (Or.inl rfl) hy₀ h0
        have a2 := hstrict (-1) y₁ (Or.inr rfl) hy₁ (by rw [h1]; norm_num)
        constructor <;> linarith
      · exact absurd (h1.trans h0.symm) hne
    obtain ⟨n, hn⟩ := hint x
    rw [hn] at hboth ⊢
    have h1 : n < 1 := by
      have : (n : ℝ) < 1 := by linarith
      exact_mod_cast this
    have h2 : -1 < n := by
      have : (-1 : ℝ) < n := by linarith
      exact_mod_cast this
    have : n = 0 := by omega
    rw [this, Int.cast_zero]

/-- Any linear subspace `H ≤ F₂^N` contained in the Hamming ball `B_k` satisfies
    `|H| ≤ 2^k` (by Gaussian elimination onto `dim H` free coordinates). -/
theorem subspace_in_ball_card_le {N k : ℕ} (H : Submodule (ZMod 2) (Cube N))
    (hball : ∀ x ∈ H, hammingWeight x ≤ k) :
    Fintype.card H ≤ 2 ^ k := by
  obtain ⟨S, hsurj, hinj⟩ := info_set H
  rw [card_eq_of_info_set H S hsurj hinj]
  apply Nat.pow_le_pow_right (by norm_num)
  obtain ⟨h, hh, hag⟩ := hsurj (fun _ => 1)
  refine le_trans ?_ (hball h hh)
  rw [← card_supp]
  apply Finset.card_le_card
  intro i hi
  rw [mem_supp, hag i hi]
  exact one_ne_zero

/-- Structure of `supp f` at unit excess: a systematic form in which every information
    coordinate `i ∈ S` has exactly one parity coordinate `r i ∉ S`, with even fibres. -/
theorem unit_excess_structure {N k : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (H : Finset (Edge N)) (hcard : H.card = 2 ^ (k - 1) + 1) (hunif : IsUniform k H)
    (u : Edge N → Fin N → Bool) (hcov : AntipodalCovers H u) :
    ∃ (K : Submodule (ZMod 2) (Cube N)) (y₀ : Cube N) (S : Finset (Fin N)) (r : Fin N → Fin N),
      (∀ x, dpF H (fun E => b2v (u E)) (fun y => Even (hammingWeight y))
        ((2 ^ (k - 1) : ℕ) : ℝ) x = if x ∈ K then chi x y₀ else 0) ∧
      S.card = k ∧
      (∀ i ∈ S, r i ∉ S) ∧
      (∀ i ∈ S, bit i + bit (r i) ∈ K) ∧
      (∀ h ∈ K, (∀ i ∈ S, h i = 0) → h = 0) ∧
      (∀ ρ ∈ S.image r, Even (S.filter (fun i => r i = ρ)).card) ∧
      2 ^ (k - 1) + 1 ≤ ∏ ρ ∈ S.image r, ((S.filter (fun i => r i = ρ)).card + 1) := by
  have hk0 : 0 < k := by omega
  have hP0 : Even (hammingWeight (0 : Cube N)) := by rw [hammingWeight_zero]; exact ⟨0, rfl⟩
  have hPk : ∀ y : Cube N, hammingWeight y = k → Even (hammingWeight y) := by
    intro y hy; rw [hy]; exact heven
  have hpd := dpF_antipodal_posDef (by omega : 2 ≤ k) H hunif u hcov
  have hf0 := dpF_zero (H := H) (v := fun E => b2v (u E)) (c := 2 ^ (k - 1))
    (P := fun y => Even (hammingWeight y)) hcard hP0
  have htop := dpF_topSupport_card (H := H) (v := fun E => b2v (u E)) (c := 2 ^ (k - 1))
    (P := fun y => Even (hammingWeight y)) hk0 hcard hunif hPk
  have hsupp := dpF_supported (H := H) (v := fun E => b2v (u E)) (c := 2 ^ (k - 1))
    (P := fun y => Even (hammingWeight y)) hunif
  have hev := fun (y : Cube N) => dpF_ne_zero_imp (H := H) (v := fun E => b2v (u E))
    (c := 2 ^ (k - 1)) (P := fun y => Even (hammingWeight y)) hP0 (y := y)
  have hf1 : dpF H (fun E => b2v (u E)) (fun y => Even (hammingWeight y))
      ((2 ^ (k - 1) : ℕ) : ℝ) 0 = 1 := by
    rw [hf0]; push_cast; ring
  obtain ⟨K, y₀, hK⟩ := unit_excess_supp_is_subspace dpF_isInt hpd hf1
  set F := dpF H (fun E => b2v (u E)) (fun y => Even (hammingWeight y))
      ((2 ^ (k - 1) : ℕ) : ℝ) with hF
  have hne : ∀ x ∈ K, F x ≠ 0 := by
    intro x hx
    rw [hK x, if_pos hx]
    rcases chi_cases x y₀ with h | h <;> rw [h] <;> norm_num
  have hball : ∀ x ∈ K, hammingWeight x ≤ k := by
    intro x hx
    by_contra hgt
    exact hne x hx (hsupp x (by omega))
  have hevK : ∀ x ∈ K, Even (hammingWeight x) := fun x hx => hev x (hne x hx)
  have htopK : ∀ x ∈ topSupport k F, x ∈ K ∧ hammingWeight x = k := by
    intro x hx
    simp only [topSupport, topLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨?_, hx.1⟩
    by_contra hn
    exact hx.2 (by rw [hK x, if_neg hn])
  obtain ⟨S, hsurj, hinj⟩ := info_set K
  have hKcard := card_eq_of_info_set K S hsurj hinj
  obtain ⟨h1, hh1, hag1⟩ := hsurj (fun _ => 1)
  have hSsub : S ⊆ supp h1 := by
    intro i hi
    rw [mem_supp, hag1 i hi]
    exact one_ne_zero
  have hSle : S.card ≤ k :=
    le_trans (Finset.card_le_card hSsub) (by rw [card_supp]; exact hball h1 hh1)
  have hSge : k ≤ S.card := by
    have hle : (topSupport k F).card ≤ Fintype.card K := by
      calc (topSupport k F).card
          ≤ (Finset.univ.filter (fun x : Cube N => x ∈ K)).card := by
            apply Finset.card_le_card
            intro x hx
            simp [(htopK x hx).1]
        _ = Fintype.card K := by rw [Fintype.card_subtype]
    rw [htop, hKcard] at hle
    have hlt : 2 ^ (k - 1) < 2 ^ S.card := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    omega
  have hScard : S.card = k := le_antisymm hSle hSge
  have hsupp1 : supp h1 = S := by
    symm
    apply Finset.eq_of_subset_of_card_le hSsub
    rw [card_supp, hScard]
    exact hball h1 hh1
  have h1out : ∀ j, j ∉ S → h1 j = 0 := by
    intro j hj
    by_contra hn
    exact hj (hsupp1 ▸ mem_supp.mpr hn)
  have hr : ∀ i ∈ S, ∃ ρ, ρ ∉ S ∧ bit i + bit ρ ∈ K := by
    intro i hi
    obtain ⟨e, he, hag⟩ := hsurj (bit i)
    set T := supp e \ S with hT
    have hei : e i = 1 := by rw [hag i hi, bit_self]
    have hsub : S.erase i ∪ T ⊆ supp (h1 + e) := by
      intro j hj
      rw [mem_supp, Pi.add_apply]
      rcases Finset.mem_union.mp hj with hj | hj
      · have hjS := Finset.mem_of_mem_erase hj
        rw [hag1 j hjS, hag j hjS, bit_ne (Finset.ne_of_mem_erase hj), add_zero]
        exact one_ne_zero
      · rw [hT, Finset.mem_sdiff] at hj
        rw [h1out j hj.2, zero_add]
        exact mem_supp.mp hj.1
    have hdisj : Disjoint (S.erase i) T := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      rw [hT, Finset.mem_sdiff] at hj'
      exact hj'.2 (Finset.mem_of_mem_erase hj)
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hi, card_supp, hScard] at hc1
    have hc2 := hball _ (K.add_mem hh1 he)
    have hTle : T.card ≤ 1 := by omega
    have hsuppe : supp e = insert i T := by
      ext j
      rw [Finset.mem_insert, hT, Finset.mem_sdiff]
      constructor
      · intro hj
        by_cases hjS : j ∈ S
        · left
          by_contra hne'
          rw [mem_supp, hag j hjS, bit_ne hne'] at hj
          exact hj rfl
        · exact Or.inr ⟨hj, hjS⟩
      · rintro (rfl | hj)
        · rw [mem_supp, hei]; exact one_ne_zero
        · exact hj.1
    have hiT : i ∉ T := by
      rw [hT, Finset.mem_sdiff]
      exact fun h => h.2 hi
    have hwe : hammingWeight e = T.card + 1 := by
      rw [← card_supp, hsuppe, Finset.card_insert_of_notMem hiT]
    have hee := hevK e he
    rw [hwe] at hee
    have hT1 : T.card = 1 := by
      rcases hee with ⟨j, hj⟩; omega
    obtain ⟨ρ, hρ⟩ := Finset.card_eq_one.mp hT1
    have hρT : ρ ∈ T := by rw [hρ]; simp
    have hρS : ρ ∉ S := by
      rw [hT, Finset.mem_sdiff] at hρT; exact hρT.2
    have hiρ : i ≠ ρ := fun h => hρS (h ▸ hi)
    refine ⟨ρ, hρS, ?_⟩
    have heq : bit i + bit ρ = e := by
      apply supp_injective
      rw [hsuppe, hρ]
      ext j
      rw [mem_supp, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : j = i
      · subst h1
        rw [bit_self, bit_ne hiρ, add_zero]
        simp
      · by_cases h2 : j = ρ
        · subst h2
          rw [bit_self, bit_ne h1, zero_add]
          simp
        · rw [bit_ne h1, bit_ne h2, add_zero]
          simp [h1, h2]
    rw [heq]; exact he
  choose! r hr1 hr2 using hr
  have hrne : ∀ i ∈ S, ∀ j ∈ S, i ≠ r j := fun i hi j hj h => hr1 j hj (h ▸ hi)
  -- two zeros in one fibre are impossible at top weight
  have hkey : ∀ h ∈ K, hammingWeight h = k → ∀ i ∈ S, ∀ j ∈ S, r i = r j → h i = 0 → h j = 0 →
      i = j := by
    intro h hh hw i hi j hj hrr h0i h0j
    by_contra hij
    have hmem : h + ((bit i + bit (r i)) + (bit j + bit (r j))) ∈ K :=
      K.add_mem hh (K.add_mem (hr2 i hi) (hr2 j hj))
    have hsimp : (bit i + bit (r i)) + (bit j + bit (r j)) = (bit i + bit j : Cube N) := by
      rw [← hrr]
      have h2 := cube_add_self (bit (r i))
      calc (bit i + bit (r i)) + (bit j + bit (r i))
          = bit i + bit j + (bit (r i) + bit (r i)) := by abel
        _ = _ := by rw [h2, add_zero]
    rw [hsimp] at hmem
    have hsub : insert i (insert j (supp h)) ⊆ supp (h + (bit i + bit j)) := by
      intro l hl
      rw [mem_supp, Pi.add_apply, Pi.add_apply]
      rcases Finset.mem_insert.mp hl with rfl | hl
      · rw [h0i, bit_self, bit_ne hij]; simp
      rcases Finset.mem_insert.mp hl with rfl | hl
      · rw [h0j, bit_self, bit_ne (Ne.symm hij)]; simp
      · have hl0 := mem_supp.mp hl
        have h3 : l ≠ i := fun h => hl0 (h ▸ h0i)
        have h4 : l ≠ j := fun h => hl0 (h ▸ h0j)
        rw [bit_ne h3, bit_ne h4]; simpa using hl0
    have hc := Finset.card_le_card hsub
    have n1 : j ∉ supp h := by rw [mem_supp]; simp [h0j]
    have n2 : i ∉ insert j (supp h) := by
      rw [Finset.mem_insert, mem_supp]; simp [h0i, hij]
    rw [Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1, card_supp, card_supp,
      hw] at hc
    have := hball _ hmem
    omega
  refine ⟨K, y₀, S, r, hK, hScard, hr1, hr2, hinj, ?_, ?_⟩
  · -- evenness of the fibres
    intro ρ hρ
    obtain ⟨i₀, hi₀, hri₀⟩ := Finset.mem_image.mp hρ
    have hρS : ρ ∉ S := hri₀ ▸ hr1 i₀ hi₀
    have hz : ∑ i ∈ S, (bit i + bit (r i)) ∈ K := K.sum_mem fun i hi => hr2 i hi
    have hval : ∀ j ∈ S, (∑ i ∈ S, (bit i + bit (r i))) j = 1 := by
      intro j hj
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · rw [Pi.add_apply, bit_self, bit_ne (hrne j hj j hj), add_zero]
      · intro i hi hij
        rw [Pi.add_apply, bit_ne (Ne.symm hij), bit_ne (hrne j hj i hi), add_zero]
      · intro h; exact absurd hj h
    have hzero := hinj _ (K.sub_mem hz hh1) (by
      intro i hi
      rw [Pi.sub_apply, hval i hi, hag1 i hi, sub_self])
    have hρ0 := congr_fun hzero ρ
    rw [Pi.sub_apply, h1out ρ hρS, sub_zero, Finset.sum_apply, Pi.zero_apply] at hρ0
    rw [← natCast_zmod2_eq_zero_iff, ← hρ0, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hρi : ρ ≠ i := fun h => hρS (h ▸ hi)
    rw [Pi.add_apply, bit_ne hρi, zero_add]
    by_cases h : r i = ρ
    · rw [if_pos h, h, bit_self, Nat.cast_one]
    · rw [if_neg h, bit_ne (Ne.symm h), Nat.cast_zero]
  · -- counting top-weight vectors
    let t : Fin N → Finset (Fin N) := fun ρ => insert ρ (S.filter (fun i => r i = ρ))
    have htcard : ∀ ρ, (t ρ).card = (S.filter (fun i => r i = ρ)).card + 1 := by
      intro ρ
      apply Finset.card_insert_of_notMem
      intro h
      rw [Finset.mem_filter] at h
      exact hrne ρ h.1 ρ h.1 h.2.symm
    let φ : Cube N → Fin N → Fin N := fun h ρ =>
      if hex : ∃ i ∈ S, r i = ρ ∧ h i = 0 then hex.choose else ρ
    have hφ : ∀ h ∈ topSupport k F, ∀ i ∈ S, (h i = 0 ↔ φ h (r i) = i) := by
      intro h hh i hi
      obtain ⟨hhK, hw⟩ := htopK h hh
      constructor
      · intro h0
        have hex : ∃ j ∈ S, r j = r i ∧ h j = 0 := ⟨i, hi, rfl, h0⟩
        have hs := hex.choose_spec
        have : φ h (r i) = hex.choose := dif_pos hex
        rw [this]
        exact hkey h hhK hw _ hs.1 i hi hs.2.1 hs.2.2 h0
      · intro h0
        by_cases hex : ∃ j ∈ S, r j = r i ∧ h j = 0
        · have hs := hex.choose_spec
          have : φ h (r i) = hex.choose := dif_pos hex
          rw [this] at h0
          have h2 := hs.2.2
          rwa [h0] at h2
        · have : φ h (r i) = r i := dif_neg hex
          rw [this] at h0
          exact absurd h0.symm (hrne i hi i hi)
    calc 2 ^ (k - 1) + 1 = (topSupport k F).card := htop.symm
      _ ≤ (Fintype.piFinset t).card := by
          apply Finset.card_le_card_of_injOn φ
          · intro h _
            rw [Finset.mem_coe, Fintype.mem_piFinset]
            intro ρ
            by_cases hex : ∃ i ∈ S, r i = ρ ∧ h i = 0
            · have hs := hex.choose_spec
              have : φ h ρ = hex.choose := dif_pos hex
              rw [this]
              exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs.1, hs.2.1⟩)
            · have : φ h ρ = ρ := dif_neg hex
              rw [this]
              exact Finset.mem_insert_self _ _
          · intro h hh h' hh' heq
            rw [Finset.mem_coe] at hh hh'
            have hzero := hinj _ (K.sub_mem (htopK h hh).1 (htopK h' hh').1) (by
              intro i hi
              have a1 := hφ h hh i hi
              have a2 := hφ h' hh' i hi
              rw [← heq, ← a1] at a2
              rw [Pi.sub_apply]
              rcases zmod2_cases (h i) with b | b <;> rcases zmod2_cases (h' i) with b' | b'
              · rw [b, b', sub_self]
              · exact absurd (a2.mpr b) (by rw [b']; exact one_ne_zero)
              · exact absurd (a2.mp b') (by rw [b]; exact one_ne_zero)
              · rw [b, b', sub_self])
            exact sub_eq_zero.mp hzero
      _ = ∏ ρ, ((S.filter (fun i => r i = ρ)).card + 1) := by
          rw [Fintype.card_piFinset]
          exact Finset.prod_congr rfl fun ρ _ => htcard ρ
      _ = ∏ ρ ∈ S.image r, ((S.filter (fun i => r i = ρ)).card + 1) := by
          symm
          apply Finset.prod_subset (Finset.subset_univ _)
          intro ρ _ hρ
          have : S.filter (fun i => r i = ρ) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro i hi h
            exact hρ (Finset.mem_image.mpr ⟨i, hi, h⟩)
          simp [this]

private lemma fin3_mem : ∀ a i : Fin 3, (a = i + 1 ∨ a = i + 2) ↔ a ≠ i := by decide

private lemma fin3_pair : ∀ i a a' : Fin 3, a ≠ i → a' ≠ i → a ≠ a' →
    (a = i + 1 ∧ a' = i + 2) ∨ (a = i + 2 ∧ a' = i + 1) := by decide

private lemma fin3_both : ∀ i i' : Fin 3, (i + 1 ≠ i' ∧ i + 2 ≠ i') ↔ i' = i := by decide

private lemma fin3_ne12 : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide

private lemma fin3_ne1 : ∀ i : Fin 3, i + 1 ≠ i := by decide

private lemma fin3_ne2 : ∀ i : Fin 3, i + 2 ≠ i := by decide

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, P j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma inj3 {A : Type*} {x y z : A} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    Function.Injective ![x, y, z] := by
  suffices h : ∀ a b : Fin 3, ![x, y, z] a = ![x, y, z] b → a = b from fun a b => h a b
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)
  · exact fun _ => rfl
  · exact fun h => absurd h h1
  · exact fun h => absurd h h2
  · exact fun h => absurd h.symm h1
  · exact fun _ => rfl
  · exact fun h => absurd h h3
  · exact fun h => absurd h.symm h2
  · exact fun h => absurd h.symm h3
  · exact fun _ => rfl

/-- Section 8, `k = 4`: the nine edges form a `3 × 3` array and give the matrices `C`, `D`. -/
theorem k4_array {N : ℕ} (H : Finset (Edge N)) (hcard : H.card = 2 ^ (4 - 1) + 1)
    (hunif : IsUniform 4 H) (v : Edge N → Cube N) (K : Submodule (ZMod 2) (Cube N)) (y₀ : Cube N)
    (hK : ∀ x, dpF H v (fun y => Even (hammingWeight y)) ((2 ^ (4 - 1) : ℕ) : ℝ) x =
      if x ∈ K then chi x y₀ else 0)
    (α β : Fin 3 → Fin N) (hα : Function.Injective α) (hβ : Function.Injective β)
    (hαβ : ∀ a b, α a ≠ β b)
    (hA : ∀ a a', bit (α a) + bit (α a') ∈ K) (hB : ∀ b b', bit (β b) + bit (β b') ∈ K)
    (hAB : ∀ a b, bit (α a) + bit (β b) ∉ K) :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      (∀ a : Fin 3, C a a = 0) ∧
      (∀ i : Fin 3, d i = 1 ∨ d i = -1) ∧
      SmallExact.V3 * C * SmallExact.V3ᵀ +
        SmallExact.W3 * Matrix.diagonal d * SmallExact.W3ᵀ = 0 := by
  have hPk : ∀ y : Cube N, hammingWeight y = 4 → Even (hammingWeight y) := by
    intro y hy; rw [hy]; exact ⟨2, rfl⟩
  let e : Fin 3 → Fin 3 → Edge N := fun i j => {α (i + 1), α (i + 2), β (j + 1), β (j + 2)}
  have hmα : ∀ i j a, α a ∈ e i j ↔ a ≠ i := by
    intro i j a
    simp only [e, Finset.mem_insert, Finset.mem_singleton, hα.eq_iff, hαβ, or_false]
    exact fin3_mem a i
  have hmβ : ∀ i j b, β b ∈ e i j ↔ b ≠ j := by
    intro i j b
    simp only [e, Finset.mem_insert, Finset.mem_singleton, hβ.eq_iff, (hαβ _ _).symm, false_or]
    exact fin3_mem b j
  have hind : ∀ i j, ind (e i j) =
      (bit (α (i + 1)) + bit (α (i + 2))) + (bit (β (j + 1)) + bit (β (j + 2))) := by
    intro i j
    have n1 : α (i + 1) ≠ α (i + 2) := fun h => fin3_ne12 i (hα h)
    have n2 : β (j + 1) ≠ β (j + 2) := fun h => fin3_ne12 j (hβ h)
    have n3 := hαβ (i + 1) (j + 1)
    have n4 := hαβ (i + 1) (j + 2)
    have n5 := hαβ (i + 2) (j + 1)
    have n6 := hαβ (i + 2) (j + 2)
    ext l
    simp only [ind, e, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply, bit]
    by_cases h1 : l = α (i + 1)
    · subst h1; simp [n1, n3, n4]
    by_cases h2 : l = α (i + 2)
    · subst h2; simp [n1.symm, n5, n6]
    by_cases h3 : l = β (j + 1)
    · subst h3; simp [n2, n3.symm, n5.symm]
    by_cases h4 : l = β (j + 2)
    · subst h4; simp [n2.symm, n4.symm, n6.symm]
    simp [h1, h2, h3, h4]
  have hecard : ∀ i j, (e i j).card = 4 := by
    intro i j
    have n1 : α (i + 1) ≠ α (i + 2) := fun h => fin3_ne12 i (hα h)
    have n2 : β (j + 1) ≠ β (j + 2) := fun h => fin3_ne12 j (hβ h)
    simp only [e]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n2]
    · simp [hαβ]
    · simp [hαβ, n1]
  have hKe : ∀ i j, ind (e i j) ∈ K := by
    intro i j; rw [hind]; exact K.add_mem (hA _ _) (hB _ _)
  have hchi : ∀ x : Cube N, chi x y₀ ≠ 0 := by
    intro x
    rcases chi_cases x y₀ with h | h <;> rw [h] <;> norm_num
  have heH : ∀ i j, e i j ∈ H := by
    intro i j
    have hw : hammingWeight (ind (e i j)) = 4 := by rw [hammingWeight_ind, hecard]
    have h1 := hK (ind (e i j))
    rw [if_pos (hKe i j), dpF_top (by norm_num) hunif hw (hPk _ hw), supp_ind] at h1
    by_contra hn
    rw [if_neg hn] at h1
    exact hchi _ h1.symm
  have heinj : ∀ x ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), ∀ y ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
      e x.1 x.2 = e y.1 y.2 → x = y := by
    rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    simp only at h
    have h1 := hmα i j i
    have h2 := hmα i' j' i
    have h3 := hmβ i j j
    have h4 := hmβ i' j' j
    rw [h] at h1 h3
    rw [h2] at h1
    rw [h4] at h3
    simp at h1 h3
    rw [h1, h3]
  have hHimg : H = (Finset.univ : Finset (Fin 3 × Fin 3)).image (fun x => e x.1 x.2) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro E hE
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hE
      exact heH _ _
    · rw [Finset.card_image_of_injOn (fun x hx y hy => heinj x hx y hy), hcard]
      simp
  have hsumH : ∀ g : Edge N → ℝ, ∑ E ∈ H, g E = ∑ i, ∑ j, g (e i j) := by
    intro g
    conv_lhs => rw [hHimg]
    rw [Finset.sum_image heinj, Fintype.sum_prod_type]
  -- the normalized signs
  let w : Fin 3 → Fin 3 → Cube N := fun i j => v (e i j) + y₀
  have hpair : ∀ p q : Fin N, p ≠ q →
      ∑ i, ∑ j, (if p ∈ e i j ∧ q ∈ e i j then sgn (w i j p) * sgn (w i j q) else 0) =
        if bit p + bit q ∈ K then 1 else 0 := by
    intro p q hpq
    have h1 := hK (bit p + bit q)
    have hx0 : bit p + bit q ≠ (0 : Cube N) := by
      intro h
      have := congr_fun h p
      rw [Pi.add_apply, bit_self, bit_ne hpq, add_zero] at this
      exact one_ne_zero this
    have hsuppx : supp (bit p + bit q) = {p, q} := by
      ext l
      rw [mem_supp, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases a1 : l = p
      · subst a1; rw [bit_self, bit_ne hpq]; simp
      · by_cases a2 : l = q
        · subst a2; rw [bit_self, bit_ne a1]; simp
        · rw [bit_ne a1, bit_ne a2]; simp [a1, a2]
    have hxev : Even (hammingWeight (bit p + bit q)) := by
      rw [← card_supp, hsuppx, Finset.card_pair hpq]; exact ⟨1, rfl⟩
    unfold dpF at h1
    rw [if_neg hx0, sub_zero, hsumH] at h1
    have h2 : ∀ i j, (if p ∈ e i j ∧ q ∈ e i j then sgn (w i j p) * sgn (w i j q) else 0) =
        edgeTerm (fun y => Even (hammingWeight y)) (e i j) (v (e i j)) (bit p + bit q) *
          chi (bit p + bit q) y₀ := by
      intro i j
      have hiff : (SubE (e i j) (bit p + bit q) ∧ Even (hammingWeight (bit p + bit q))) ↔
          (p ∈ e i j ∧ q ∈ e i j) := by
        rw [subE_iff, hsuppx, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, hxev⟩⟩
      by_cases h : p ∈ e i j ∧ q ∈ e i j
      · rw [if_pos h, edgeTerm_pos (hiff.mpr h).1 hxev, chi_comm _ y₀, ← chi_add_left, chi_add_right, chi_bit, chi_bit]
      · rw [if_neg h, edgeTerm_neg (fun hh => h (hiff.mp hh)), zero_mul]
    simp_rw [h2]
    simp_rw [← Finset.sum_mul]
    rw [h1]
    by_cases h : bit p + bit q ∈ K
    · rw [if_pos h, if_pos h, chi_sq]
    · rw [if_neg h, if_neg h, zero_mul]
  let p : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j a => sgn (w i j (α a))
  let q : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j b => sgn (w i j (β b))
  let c : Fin 3 → Fin 3 → ℝ := fun i j => p i j (i + 1) * p i j (i + 2)
  have hp : ∀ i j a, p i j a = 1 ∨ p i j a = -1 := fun i j a => sgn_cases _
  have hq : ∀ i j b, q i j b = 1 ∨ q i j b = -1 := fun i j b => sgn_cases _
  have hmul : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (x * y = 1 ∨ x * y = -1) := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  have hc : ∀ i j, c i j = 1 ∨ c i j = -1 := fun i j => hmul _ _ (hp _ _ _) (hp _ _ _)
  have hcq : ∀ i j, q i j (j + 1) * q i j (j + 2) = c i j := by
    intro i j
    have hw : hammingWeight (ind (e i j)) = 4 := by rw [hammingWeight_ind, hecard]
    have h1 := hK (ind (e i j))
    rw [if_pos (hKe i j), dpF_top (by norm_num) hunif hw (hPk _ hw), supp_ind,
      if_pos (heH i j)] at h1
    have h2 : chi (w i j) (ind (e i j)) = 1 := by
      simp only [w]
      rw [chi_add_left, h1, chi_comm y₀, chi_sq]
    rw [hind, chi_add_right, chi_add_right, chi_add_right, chi_bit, chi_bit, chi_bit, chi_bit] at h2
    have h3 : c i j * (q i j (j + 1) * q i j (j + 2)) = 1 := h2
    rcases hc i j with h | h <;> rw [h] at h3 ⊢ <;> linarith
  apply SignArray.sign_array p q c hp hq hc
  · intro i j a a' ha ha' haa
    rcases fin3_pair i a a' ha ha' haa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  · intro i j b b' hb hb' hbb
    rcases fin3_pair j b b' hb hb' hbb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcq i j
    · rw [mul_comm]; exact hcq i j
  · intro i
    have h := hpair (α (i + 1)) (α (i + 2)) (fun h => fin3_ne12 i (hα h))
    rw [if_pos (hA _ _)] at h
    refine Eq.trans ?_ h
    symm
    rw [Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro j _
      rw [if_pos ⟨(hmα i j _).mpr (fin3_ne1 i), (hmα i j _).mpr (fin3_ne2 i)⟩]
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rw [hmα, hmα, fin3_both]
      exact hi'
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j
    have h := hpair (β (j + 1)) (β (j + 2)) (fun h => fin3_ne12 j (hβ h))
    rw [if_pos (hB _ _)] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    symm
    rw [Finset.sum_eq_single j]
    · rw [if_pos ⟨(hmβ i j _).mpr (fin3_ne1 j), (hmβ i j _).mpr (fin3_ne2 j)⟩]
      exact hcq i j
    · intro j' _ hj'
      rw [if_neg]
      rw [hmβ, hmβ, fin3_both]
      exact hj'
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a b
    have h := hpair (α a) (β b) (hαβ a b)
    rw [if_neg (hAB a b)] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [hmα, hmβ, ne_comm (a := i), ne_comm (a := j)]
    rfl

/-- Section 8 systematic-form reduction for an antipodal cover with unit excess `s = 1`
    at even `k ≥ 4`: either the parity-group partition gives positive even parts summing
    to `k` with `2^(k-1) + 1 ≤ ∏ (aᵢ + 1)` (impossible for even `k ≥ 6`), or at `k = 4`
    the normalized `3 × 3` mixed weight-2 Fourier coefficients satisfy
    `V3 * C * V3ᵀ + W3 * diagonal d * W3ᵀ = 0` with zero diagonal `C` and `d ∈ {±1}^3`. -/
theorem even_unit_excess_partition_or_array {k : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (hcov : CanAntipodalCover k (2 ^ (k - 1) + 1)) :
    (6 ≤ k ∧ ∃ parts : List ℕ,
      (∀ a ∈ parts, Even a ∧ 0 < a) ∧
      parts.sum = k ∧
      2 ^ (k - 1) + 1 ≤ (parts.map (· + 1)).prod) ∨
    (k = 4 ∧ ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      (∀ a : Fin 3, C a a = 0) ∧
      (∀ i : Fin 3, d i = 1 ∨ d i = -1) ∧
      SmallExact.V3 * C * SmallExact.V3ᵀ +
        SmallExact.W3 * Matrix.diagonal d * SmallExact.W3ᵀ = 0) := by
  obtain ⟨N, H, hcard, hunif, u, hc⟩ := hcov
  obtain ⟨K, y₀, S, r, hK, hScard, hrS, hbit, hinj, hEv, hprod⟩ :=
    unit_excess_structure heven hk H hcard hunif u hc
  set parts : List ℕ := (S.image r).toList.map (fun ρ => (S.filter (fun i => r i = ρ)).card)
    with hpartsdef
  have hparts : ∀ a ∈ parts, Even a ∧ 0 < a := by
    intro a ha
    rw [hpartsdef, List.mem_map] at ha
    obtain ⟨ρ, hρ, rfl⟩ := ha
    rw [Finset.mem_toList] at hρ
    refine ⟨hEv ρ hρ, ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have hsum : parts.sum = k := by
    rw [hpartsdef, Finset.sum_map_toList, ← hScard]
    exact (Finset.card_eq_sum_card_image r S).symm
  have hprod' : 2 ^ (k - 1) + 1 ≤ (parts.map (· + 1)).prod := by
    rw [hpartsdef, List.map_map, Finset.prod_map_toList]
    exact hprod
  by_cases hk6 : 6 ≤ k
  · exact Or.inl ⟨hk6, parts, hparts, hsum, hprod'⟩
  · right
    have hk4 : k = 4 := by
      rcases heven with ⟨j, hj⟩; omega
    subst hk4
    refine ⟨rfl, ?_⟩
    have h22 : parts = [2, 2] :=
      SmallExact.k4_unique_partition parts hparts hsum (by simpa using hprod')
    have hlen : (S.image r).card = 2 := by
      have := congrArg List.length h22
      rw [hpartsdef, List.length_map, Finset.length_toList] at this
      simpa using this
    obtain ⟨ρ₀, ρ₁, hρ, himg⟩ := Finset.card_eq_two.mp hlen
    have hfib : ∀ ρ ∈ S.image r, (S.filter (fun i => r i = ρ)).card = 2 := by
      intro ρ hρ'
      have hmem : (S.filter (fun i => r i = ρ)).card ∈ parts := by
        rw [hpartsdef]
        exact List.mem_map.mpr ⟨ρ, Finset.mem_toList.mpr hρ', rfl⟩
      rw [h22] at hmem
      simpa using hmem
    obtain ⟨i₀, i₁, hi01, hi⟩ := Finset.card_eq_two.mp (hfib ρ₀ (by rw [himg]; simp))
    obtain ⟨j₀, j₁, hj01, hj⟩ := Finset.card_eq_two.mp (hfib ρ₁ (by rw [himg]; simp))
    have mi₀ : i₀ ∈ S ∧ r i₀ = ρ₀ := by
      have h : i₀ ∈ S.filter (fun i => r i = ρ₀) := by rw [hi]; simp
      simpa using h
    have mi₁ : i₁ ∈ S ∧ r i₁ = ρ₀ := by
      have h : i₁ ∈ S.filter (fun i => r i = ρ₀) := by rw [hi]; simp
      simpa using h
    have mj₀ : j₀ ∈ S ∧ r j₀ = ρ₁ := by
      have h : j₀ ∈ S.filter (fun i => r i = ρ₁) := by rw [hj]; simp
      simpa using h
    have mj₁ : j₁ ∈ S ∧ r j₁ = ρ₁ := by
      have h : j₁ ∈ S.filter (fun i => r i = ρ₁) := by rw [hj]; simp
      simpa using h
    have hρ₀S : ρ₀ ∉ S := mi₀.2 ▸ hrS i₀ mi₀.1
    have hρ₁S : ρ₁ ∉ S := mj₀.2 ▸ hrS j₀ mj₀.1
    have ne1 : ∀ x ∈ S, x ≠ ρ₀ := fun x hx h => hρ₀S (h ▸ hx)
    have ne2 : ∀ x ∈ S, x ≠ ρ₁ := fun x hx h => hρ₁S (h ▸ hx)
    have ne3 : ∀ x y, r x = ρ₀ → r y = ρ₁ → x ≠ y := by
      intro x y hx hy h
      apply hρ; rw [← hx, ← hy, h]
    have bi₀ : bit i₀ + bit ρ₀ ∈ K := by have := hbit i₀ mi₀.1; rwa [mi₀.2] at this
    have bi₁ : bit i₁ + bit ρ₀ ∈ K := by have := hbit i₁ mi₁.1; rwa [mi₁.2] at this
    have bj₀ : bit j₀ + bit ρ₁ ∈ K := by have := hbit j₀ mj₀.1; rwa [mj₀.2] at this
    have bj₁ : bit j₁ + bit ρ₁ ∈ K := by have := hbit j₁ mj₁.1; rwa [mj₁.2] at this
    have hall : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → ∀ j, P j := by
      intro P h0 h1 h2 j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    have hAρ : ∀ a, bit (![i₀, i₁, ρ₀] a) + bit ρ₀ ∈ K :=
      hall _ bi₀ bi₁ (by simp only [Matrix.cons_val]; rw [cube_add_self]; exact K.zero_mem)
    have hBρ : ∀ b, bit (![j₀, j₁, ρ₁] b) + bit ρ₁ ∈ K :=
      hall _ bj₀ bj₁ (by simp only [Matrix.cons_val]; rw [cube_add_self]; exact K.zero_mem)
    have htri : ∀ x y z : Cube N, x + z + (y + z) = x + y := by
      intro x y z
      have h := cube_add_self z
      calc x + z + (y + z) = x + y + (z + z) := by abel
        _ = x + y := by rw [h, add_zero]
    have hρρ : bit ρ₀ + bit ρ₁ ∉ K := by
      intro hmem
      have h0 := hinj _ hmem (by
        intro i hi'
        rw [Pi.add_apply, bit_ne (ne1 i hi'), bit_ne (ne2 i hi'), add_zero])
      have h1 := congr_fun h0 ρ₀
      rw [Pi.add_apply, bit_self, bit_ne hρ, add_zero] at h1
      exact one_ne_zero h1
    apply k4_array H hcard hunif (fun E => b2v (u E)) K y₀ hK ![i₀, i₁, ρ₀] ![j₀, j₁, ρ₁]
    · exact inj3 hi01 (ne1 i₀ mi₀.1) (ne1 i₁ mi₁.1)
    · exact inj3 hj01 (ne2 j₀ mj₀.1) (ne2 j₁ mj₁.1)
    · refine hall _ (hall _ ?_ ?_ ?_) (hall _ ?_ ?_ ?_) (hall _ ?_ ?_ ?_)
      · exact ne3 _ _ mi₀.2 mj₀.2
      · exact ne3 _ _ mi₀.2 mj₁.2
      · exact ne2 _ mi₀.1
      · exact ne3 _ _ mi₁.2 mj₀.2
      · exact ne3 _ _ mi₁.2 mj₁.2
      · exact ne2 _ mi₁.1
      · exact (ne1 _ mj₀.1).symm
      · exact (ne1 _ mj₁.1).symm
      · exact hρ
    · intro a a'
      rw [← htri _ _ (bit ρ₀)]
      exact K.add_mem (hAρ a) (hAρ a')
    · intro b b'
      rw [← htri _ _ (bit ρ₁)]
      exact K.add_mem (hBρ b) (hBρ b')
    · intro a b hmem
      apply hρρ
      have h := K.add_mem (K.add_mem hmem (hAρ a)) (hBρ b)
      have he : bit (![i₀, i₁, ρ₀] a) + bit (![j₀, j₁, ρ₁] b) +
          (bit (![i₀, i₁, ρ₀] a) + bit ρ₀) + (bit (![j₀, j₁, ρ₁] b) + bit ρ₁) =
          bit ρ₀ + bit ρ₁ := by
        have h1 := cube_add_self (bit (![i₀, i₁, ρ₀] a))
        have h2 := cube_add_self (bit (![j₀, j₁, ρ₁] b))
        calc _ = (bit (![i₀, i₁, ρ₀] a) + bit (![i₀, i₁, ρ₀] a)) +
              (bit (![j₀, j₁, ρ₁] b) + bit (![j₀, j₁, ρ₁] b)) + (bit ρ₀ + bit ρ₁) := by abel
          _ = _ := by rw [h1, h2, add_zero, zero_add]
      rwa [he] at h

/-! ## 4. Wired unit-excess impossibilities and `+2` lower bounds (0 `sorry`s below) -/

theorem antipodal_cover_gt_half {k m : ℕ} (hk : 2 ≤ k) (heven : Even k)
    (h : CanAntipodalCover k m) : 2 ^ (k - 1) < m := by
  rcases h with ⟨N, H, hcard, hunif, u, hcov⟩
  rcases antipodal_fourier_reduction hk heven H hcard hunif u hcov with
    ⟨_, _, _, _, _, hgt, _, _, _⟩
  exact hgt

theorem unary_cover_gt_pow {k m : ℕ} (hk : 2 ≤ k)
    (h : CanUnaryCover k m) : 2 ^ k < m := by
  rcases h with ⟨N, H, hcard, hunif, u, hcov⟩
  rcases unary_fourier_reduction hk H hcard hunif u hcov with
    ⟨_, _, _, _, _, hgt, _, _⟩
  exact hgt

/-- Section 8 impossibility of unit excess for even `k ≥ 4` (wires directly to
    `SmallExact.even_k_ge_six_prod_lt` and `SmallExact.three_by_three_impossibility`). -/
theorem unit_excess_antipodal_impossible {k : ℕ} (heven : Even k) (hk : 4 ≤ k) :
    ¬ CanAntipodalCover k (2 ^ (k - 1) + 1) := by
  intro hcov
  rcases even_unit_excess_partition_or_array heven hk hcov with
    ⟨hk6, parts, hparts, hsum, hprod⟩ | ⟨_, C, d, hdiagC, hd, heq⟩
  · have hlt := SmallExact.even_k_ge_six_prod_lt heven hk6 parts hparts hsum
    omega
  · exact SmallExact.three_by_three_impossibility C d hdiagC hd heq

/-- Corollary 8 impossibility of unit excess for distinct-support `k`-CNFs (`k ≥ 2`). -/
theorem unit_excess_unary_impossible {k : ℕ} (hk : 2 ≤ k) :
    ¬ CanUnaryCover k (2 ^ k + 1) := by
  intro hcov
  rcases hcov with ⟨N, H, hcard, hunif, u, hc⟩
  rcases unary_fourier_reduction hk H hcard hunif u hc with
    ⟨f, hint, hpd, hball, hf0, _, htop_card, _⟩
  have hf0_one : f 0 = 1 := by
    rw [hf0]
    push_cast
    ring
  rcases unit_excess_supp_is_subspace hint hpd hf0_one with ⟨subH, y₀, hf_eq⟩
  have hsub_ball : ∀ x ∈ subH, hammingWeight x ≤ k := by
    intro x hx
    by_contra hgt
    push_neg at hgt
    have hz := hball x hgt
    rw [hf_eq x, if_pos hx] at hz
    have habs : |chi x y₀| = 1 := chi_abs x y₀
    rw [hz, abs_zero] at habs
    norm_num at habs
  have hcard_le : Fintype.card subH ≤ 2 ^ k := subspace_in_ball_card_le subH hsub_ball
  have hsub_top : topSupport k f ⊆ Finset.univ.filter (fun x : Cube N => x ∈ subH) := by
    intro x hx
    simp only [topSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_contra hnot
    exact hx.2 (by rw [hf_eq x, if_neg hnot])
  have htop_le : (topSupport k f).card ≤ Fintype.card subH := by
    calc (topSupport k f).card
        ≤ (Finset.univ.filter (fun x : Cube N => x ∈ subH)).card := Finset.card_le_card hsub_top
      _ = Fintype.card subH := by
          rw [Fintype.card_subtype]
  omega

theorem antipodal_cover_ge_add_two {k m : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (h : CanAntipodalCover k m) : 2 ^ (k - 1) + 2 ≤ m := by
  have hgt := antipodal_cover_gt_half (by omega) heven h
  by_contra hlt
  have heq : m = 2 ^ (k - 1) + 1 := by omega
  subst heq
  exact unit_excess_antipodal_impossible heven hk h

theorem unary_cover_ge_add_two {k m : ℕ} (hk : 2 ≤ k)
    (h : CanUnaryCover k m) : 2 ^ k + 2 ≤ m := by
  have hgt := unary_cover_gt_pow hk h
  by_contra hlt
  have heq : m = 2 ^ k + 1 := by omega
  subst heq
  exact unit_excess_unary_impossible hk h

end BinaryDPGap.FourierReduction
