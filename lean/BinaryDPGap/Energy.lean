module

public import BinaryDPGap.HarmonicTools

@[expose] public section

/-!
# Section 3.1: energy from a short product of characters

The independent draws of Section 3.1 are replaced by convolution powers, so every expectation
is a finite sum.
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.Energy

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools BinaryDPGap.FourierReduction

variable {N : ℕ}

/-- Real indicator function of a finite set. -/
noncomputable def oneE (E : Finset (Cube N)) (x : Cube N) : ℝ := if x ∈ E then 1 else 0

lemma oneE_pos {E : Finset (Cube N)} {x : Cube N} (h : x ∈ E) : oneE E x = 1 := if_pos h

lemma oneE_neg {E : Finset (Cube N)} {x : Cube N} (h : x ∉ E) : oneE E x = 0 := if_neg h

lemma oneE_nonneg (E : Finset (Cube N)) (x : Cube N) : 0 ≤ oneE E x := by
  unfold oneE; split_ifs <;> norm_num

lemma oneE_le_one (E : Finset (Cube N)) (x : Cube N) : oneE E x ≤ 1 := by
  unfold oneE; split_ifs <;> norm_num

lemma sum_oneE (A : Finset (Cube N)) (F : Cube N → ℝ) :
    ∑ x, oneE A x * F x = ∑ x ∈ A, F x := by
  unfold oneE
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma oneE_sum (E : Finset (Cube N)) : ∑ x, oneE E x = (E.card : ℝ) := by
  have h := sum_oneE E (fun _ => 1)
  simpa using h

lemma oneE4 (E : Finset (Cube N)) (a b c d : Cube N) :
    oneE E a * oneE E b * oneE E c * oneE E d =
      if (a ∈ E ∧ b ∈ E ∧ c ∈ E ∧ d ∈ E) then 1 else 0 := by
  unfold oneE
  by_cases ha : a ∈ E <;> by_cases hb : b ∈ E <;> by_cases hc : c ∈ E <;>
    by_cases hd : d ∈ E <;> simp [ha, hb, hc, hd]

/-- Number of additive quadruples of `E`, as a triple sum. -/
noncomputable def en (E : Finset (Cube N)) : ℝ :=
  ∑ a : Cube N, ∑ b : Cube N, ∑ c : Cube N,
    oneE E a * oneE E b * oneE E c * oneE E (a + b + c)

lemma card_quad (E : Finset (Cube N)) :
    ((Finset.univ.filter fun q : Cube N × Cube N × Cube N × Cube N =>
      q.1 ∈ E ∧ q.2.1 ∈ E ∧ q.2.2.1 ∈ E ∧ q.2.2.2 ∈ E ∧
      q.1 + q.2.1 = q.2.2.1 + q.2.2.2).card : ℝ) = en E := by
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  unfold en
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_eq_single (a + b + c), oneE4]
  · have h : a + b = c + (a + b + c) := by
      rw [add_comm c, add_add_self]
    exact if_congr ⟨fun h' => ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩,
      fun h' => ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, h⟩⟩ rfl rfl
  · intro d _ hd
    rw [if_neg]
    rintro ⟨_, _, _, _, h'⟩
    apply hd
    rw [h', add_comm c d, add_add_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Convolution powers -/

/-- `j`-fold convolution power of `ω`. -/
noncomputable def cp (ω : Cube N → ℝ) : ℕ → Cube N → ℝ
  | 0 => fun z => if z = 0 then 1 else 0
  | (j + 1) => fun z => ∑ x : Cube N, ω x * cp ω j (z + x)

lemma cp_succ (ω : Cube N → ℝ) (j : ℕ) (z : Cube N) :
    cp ω (j + 1) z = ∑ x : Cube N, ω x * cp ω j (z + x) := rfl

lemma cp_char (ω : Cube N → ℝ) (γ : Cube N) (j : ℕ) :
    ∑ z, cp ω j z * chi z γ = (∑ x, ω x * chi x γ) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single (0 : Cube N)]
    · simp [cp, chi_zero_left]
    · intro z _ hz; simp [cp, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ j ih =>
    simp only [cp_succ, Finset.sum_mul]
    rw [Finset.sum_comm, pow_succ', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [← ih, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun z => ?_
    simp only [Equiv.coe_addRight]
    rw [chi_add_left]
    linear_combination -(ω x * cp ω j (z + x) * chi z γ) * chi_sq x γ

lemma cp_abs (ω : Cube N → ℝ) (j : ℕ) :
    ∀ z, |cp ω j z| ≤ cp (fun x => |ω x|) j z := by
  induction j with
  | zero =>
    intro z
    simp only [cp]
    split_ifs <;> simp
  | succ j ih =>
    intro z
    rw [cp_succ, cp_succ]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro x _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)

lemma cp_one (ω : Cube N → ℝ) (z : Cube N) : cp ω 1 z = ω z := by
  rw [cp_succ, Finset.sum_eq_single z]
  · rw [cube_add_self]; simp [cp]
  · intro x _ hx
    have : z + x ≠ 0 := by
      intro h
      rw [← cube_sub_eq_add, sub_eq_zero] at h
      exact hx h.symm
    simp [cp, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cp_four (ω : Cube N → ℝ) :
    cp ω 4 0 = ∑ a, ∑ b, ∑ c, ω a * ω b * ω c * ω (a + b + c) := by
  rw [cp_succ]
  apply Finset.sum_congr rfl
  intro a _
  rw [cp_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [cp_succ, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [cp_one, zero_add]
  ring

lemma cp_zero_eval (ω : Cube N → ℝ) (m : ℕ) :
    cp ω m 0 = (2 : ℝ)⁻¹ ^ N * ∑ γ, (∑ x, ω x * chi x γ) ^ m := by
  rw [← fourier_inversion (cp ω m) 0, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [chi_zero_left, mul_one]
  unfold fourier
  rw [cp_char]

lemma cp_sum (ν : Cube N → ℝ) (h : ∑ x, ν x = 1) (j : ℕ) : ∑ z, cp ν j z = 1 := by
  have h1 := cp_char ν 0 j
  simp only [chi_zero_right, mul_one] at h1
  rw [h1, h, one_pow]

lemma cp_le_four (ν : Cube N → ℝ) (ha : ∀ γ, |∑ x, ν x * chi x γ| ≤ 1) (j : ℕ)
    (hj : Odd j) (h3 : 3 ≤ j) : cp ν (j + 1) 0 ≤ cp ν 4 0 := by
  rw [cp_zero_eval, cp_zero_eval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro γ _
  have he : Even (j + 1) := hj.add_one
  have he4 : Even 4 := by decide
  rw [← he.pow_abs, ← he4.pow_abs (∑ x, ν x * chi x γ)]
  exact pow_le_pow_of_le_one (abs_nonneg _) (ha γ) (by omega)

lemma pairing (u ω : Cube N → ℝ) (j : ℕ) :
    ∑ γ, fourier u γ * (∑ x, ω x * chi x γ) ^ j = ∑ z, cp ω j z * u z := by
  have h1 : ∀ γ, fourier u γ * (∑ x, ω x * chi x γ) ^ j =
      ∑ z, cp ω j z * (fourier u γ * chi z γ) := by
    intro γ
    rw [← cp_char, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _; ring
  rw [Finset.sum_congr rfl fun γ _ => h1 γ, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.mul_sum, fourier_inversion]

/-! ## The complex product -/

lemma im_I_pow_even {j : ℕ} (h : Even j) : (Complex.I ^ j).im = 0 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : Complex.I ^ (k + k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [← two_mul, pow_mul, Complex.I_sq]; push_cast; rfl
  rw [h1, Complex.ofReal_im]

lemma abs_im_I_pow (j : ℕ) : |(Complex.I ^ j).im| ≤ 1 := by
  refine le_trans (Complex.abs_im_le_norm _) ?_
  rw [norm_pow, Complex.norm_I, one_pow]

lemma im_expand (x : ℝ) (t : ℕ) : ((((x : ℝ) : ℂ) * Complex.I + 1) ^ t).im =
    ∑ j ∈ Finset.range (t + 1), x ^ j * (Complex.I ^ j).im * (t.choose j : ℝ) := by
  rw [add_pow, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : ((x : ℝ) : ℂ) ^ j * Complex.I ^ j * (t.choose j : ℂ) =
      ((x ^ j * (t.choose j : ℝ) : ℝ) : ℂ) * Complex.I ^ j := by
    push_cast; ring
  rw [one_pow, mul_one, mul_pow, h1, Complex.im_ofReal_mul]
  ring

lemma norm_bound (x : ℝ) (t : ℕ) (hx : (t : ℝ) * x ^ 2 ≤ 1) :
    ‖(((x : ℝ) : ℂ) * Complex.I + 1) ^ t‖ ≤ 2 := by
  have h1 : ‖((x : ℝ) : ℂ) * Complex.I + 1‖ ^ 2 = x ^ 2 + 1 := by
    have hre : (((x : ℝ) : ℂ) * Complex.I + 1).re = 1 := by simp
    have him : (((x : ℝ) : ℂ) * Complex.I + 1).im = x := by simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  rw [norm_pow]
  set y := ‖((x : ℝ) : ℂ) * Complex.I + 1‖
  have hy : 0 ≤ y := norm_nonneg _
  have h2 : (y ^ t) ^ 2 ≤ 4 := by
    calc (y ^ t) ^ 2 = (x ^ 2 + 1) ^ t := by rw [← h1, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (Real.exp (x ^ 2)) ^ t := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) t
      _ = Real.exp ((t : ℝ) * x ^ 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hx
      _ ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have h3 : 0 ≤ y ^ t := pow_nonneg hy t
  nlinarith

lemma exp_small {s : ℝ} (hs : 1 ≤ s) : Real.exp (-100 * s) ≤ 1 / 100 := by
  have h1 : Real.exp (-100 * s) * Real.exp (100 * s) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h2 := Real.add_one_le_exp (100 * s)
  have h3 := Real.exp_pos (-100 * s)
  nlinarith

/-- **Section 3.1.** -/
theorem energy_bound {s : ℕ} (hs : 1 ≤ s) (u : Cube N → ℝ) (uZ : Cube N → ℤ)
    (hnorm : spectralNorm u ≤ (s : ℝ))
    (hclose : ∀ x : Cube N, |u x - (uZ x : ℝ)| ≤ Real.exp (-100 * (s : ℝ)))
    (E : Finset (Cube N)) (hE : ∀ x, x ∈ E ↔ uZ x ≠ 0) (hne : E.Nonempty) :
    Real.exp (-10 * (s : ℝ)) * (E.card : ℝ) ^ 3 ≤ en E := by
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hτ1 := exp_small hsr
  have hτ0 : 0 < Real.exp (-100 * (s : ℝ)) := Real.exp_pos _
  set τ : ℝ := Real.exp (-100 * (s : ℝ)) with hτ
  have hn0 : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  set n : ℝ := (E.card : ℝ) with hn
  let ε : Cube N → ℝ := fun x => if 0 ≤ u x then 1 else -1
  let ν : Cube N → ℝ := fun x => n⁻¹ * oneE E x
  let ω : Cube N → ℝ := fun x => ν x * ε x
  have hν0 : ∀ x, 0 ≤ ν x := fun x => mul_nonneg (inv_nonneg.mpr hn0.le) (oneE_nonneg E x)
  have hεabs : ∀ x, |ε x| = 1 := by
    intro x; simp only [ε]; split_ifs <;> simp
  have hεu : ∀ x, ε x * u x = |u x| := by
    intro x; simp only [ε]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hωabs : ∀ x, |ω x| = ν x := by
    intro x
    change |ν x * ε x| = ν x
    rw [abs_mul, hεabs, mul_one, abs_of_nonneg (hν0 x)]
  have hων : (fun x => |ω x|) = ν := funext hωabs
  have hνsum : ∑ x, ν x = 1 := by
    change ∑ x, n⁻¹ * oneE E x = 1
    rw [← Finset.mul_sum, oneE_sum]
    exact inv_mul_cancel₀ hn0.ne'
  have ha1 : ∀ γ, |∑ x, ν x * chi x γ| ≤ 1 := by
    intro γ
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    rw [← hνsum]
    apply Finset.sum_congr rfl
    intro x _
    rw [abs_mul, chi_abs, mul_one, abs_of_nonneg (hν0 x)]
  let c : Cube N → ℝ := fun γ => ∑ x, ω x * chi x γ
  have hc1 : ∀ γ, |c γ| ≤ 1 := by
    intro γ
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    rw [← hνsum]
    apply Finset.sum_congr rfl
    intro x _
    rw [abs_mul, chi_abs, mul_one, hωabs]
  set δ0 : ℝ := n * cp ν 4 0 with hδ0
  let A : ℕ → ℝ := fun j => ∑ γ, fourier u γ * c γ ^ j
  have hA : ∀ j, A j = ∑ z, cp ω j z * u z := fun j => pairing u ω j
  -- higher odd products
  have hodd : ∀ j, Odd j → 3 ≤ j → |A j| ≤ s * δ0 + τ := by
    intro j hj h3
    have hb : ∀ z, |cp ω j z * u z| ≤ cp ν j z * (s * oneE E z + τ) := by
      intro z
      have h1 : |cp ω j z| ≤ cp ν j z := by
        have h := cp_abs ω j z
        rwa [hων] at h
      have h2 : |u z| ≤ s * oneE E z + τ := by
        by_cases hz : z ∈ E
        · rw [oneE_pos hz]
          have := abs_le_spectralNorm u z
          linarith
        · rw [oneE_neg hz]
          have h0 : uZ z = 0 := by
            by_contra h; exact hz ((hE z).mpr h)
          have := hclose z
          rw [h0, Int.cast_zero, sub_zero] at this
          linarith
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
    have e2 : cp ν (j + 1) 0 = n⁻¹ * ∑ z, cp ν j z * oneE E z := by
      rw [cp_succ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [zero_add]
      change n⁻¹ * oneE E x * cp ν j x = _
      ring
    have e4 : ∑ z, cp ν j z * oneE E z = n * cp ν (j + 1) 0 := by
      rw [e2, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
    have e3 := cp_sum ν hνsum j
    rw [hA]
    calc |∑ z, cp ω j z * u z| ≤ ∑ z, |cp ω j z * u z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, cp ν j z * (s * oneE E z + τ) := Finset.sum_le_sum fun z _ => hb z
      _ = s * ∑ z, cp ν j z * oneE E z + τ * ∑ z, cp ν j z := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro z _; ring
      _ = s * (n * cp ν (j + 1) 0) + τ := by rw [e3, e4, mul_one]
      _ ≤ s * δ0 + τ := by
          have h4 := cp_le_four ν ha1 j hj h3
          have h5 := mul_le_mul_of_nonneg_left h4 hn0.le
          have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ s)
          linarith
  -- the linear term
  have hA1 : 1 - τ ≤ A 1 := by
    rw [hA]
    have h1 : ∑ z, ν z * (1 - τ) = 1 - τ := by rw [← Finset.sum_mul, hνsum, one_mul]
    rw [← h1]
    apply Finset.sum_le_sum
    intro z _
    rw [cp_one]
    have h2 : ω z * u z = ν z * |u z| := by
      change ν z * ε z * u z = _
      rw [mul_assoc, hεu]
    rw [h2]
    by_cases hz : z ∈ E
    · apply mul_le_mul_of_nonneg_left _ (hν0 z)
      have h3 : (1 : ℝ) ≤ |(uZ z : ℝ)| := by
        exact_mod_cast Int.one_le_abs ((hE z).mp hz)
      have h4 := hclose z
      have h5 := abs_sub_abs_le_abs_sub (uZ z : ℝ) (u z)
      rw [abs_sub_comm] at h5
      linarith
    · have h3 : ν z = 0 := by
        change n⁻¹ * oneE E z = 0
        rw [oneE_neg hz, mul_zero]
      rw [h3]; simp
  -- the product
  let t : ℕ := 64 * s ^ 2
  let lam : ℝ := (8 * (s : ℝ))⁻¹
  have hs0 : (0 : ℝ) < 8 * (s : ℝ) := by linarith
  have hlam0 : 0 < lam := inv_pos.mpr hs0
  have hlam : lam * (8 * (s : ℝ)) = 1 := inv_mul_cancel₀ hs0.ne'
  have htr : (t : ℝ) = (8 * (s : ℝ)) ^ 2 := by
    change ((64 * s ^ 2 : ℕ) : ℝ) = _
    push_cast; ring
  have ht1 : (t : ℝ) * lam ^ 2 = 1 := by
    rw [htr, ← mul_pow, mul_comm, hlam, one_pow]
  have ht2 : lam * t = 8 * s := by
    rw [htr, sq, ← mul_assoc, hlam, one_mul]
  have htpos : 1 ≤ t := by
    have : 0 < s ^ 2 := by positivity
    change 1 ≤ 64 * s ^ 2
    omega
  set S : ℝ := ∑ γ, fourier u γ *
    ((((lam * c γ : ℝ) : ℂ) * Complex.I + 1) ^ t).im with hS
  have hSle : |S| ≤ 2 * s := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have h1 : ∀ γ ∈ (Finset.univ : Finset (Cube N)), |fourier u γ *
        ((((lam * c γ : ℝ) : ℂ) * Complex.I + 1) ^ t).im| ≤ |fourier u γ| * 2 := by
      intro γ _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine le_trans (Complex.abs_im_le_norm _) (norm_bound _ _ ?_)
      have h2 : c γ ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hc1 γ)
      calc (t : ℝ) * (lam * c γ) ^ 2 = (t * lam ^ 2) * c γ ^ 2 := by ring
        _ ≤ 1 := by rw [ht1, one_mul]; exact h2
    refine le_trans (Finset.sum_le_sum h1) ?_
    rw [← Finset.sum_mul]
    unfold spectralNorm at hnorm
    linarith
  have hSexp : S = ∑ j ∈ Finset.range (t + 1),
      lam ^ j * (Complex.I ^ j).im * (t.choose j : ℝ) * A j := by
    rw [hS]
    simp_rw [im_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change _ = lam ^ j * (Complex.I ^ j).im * (t.choose j : ℝ) * ∑ γ, fourier u γ * c γ ^ j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [mul_pow]; ring
  have h1mem : 1 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h1mem] at hSexp
  have hterm : lam ^ 1 * (Complex.I ^ 1).im * (t.choose 1 : ℝ) * A 1 = 8 * s * A 1 := by
    rw [pow_one, pow_one, Complex.I_im, Nat.choose_one_right, mul_one, ht2]
  have hδ00 : 0 ≤ δ0 := by
    apply mul_nonneg hn0.le
    rw [cp_four]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (hν0 _) (hν0 _)) (hν0 _)) (hν0 _)
  have hB0 : 0 ≤ s * δ0 + τ := by positivity
  have hrest : |∑ j ∈ (Finset.range (t + 1)).erase 1,
      lam ^ j * (Complex.I ^ j).im * (t.choose j : ℝ) * A j| ≤
      Real.exp (8 * s) * (s * δ0 + τ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have h1 : ∀ j ∈ (Finset.range (t + 1)).erase 1,
        |lam ^ j * (Complex.I ^ j).im * (t.choose j : ℝ) * A j| ≤
        lam ^ j * 1 ^ (t - j) * (t.choose j : ℝ) * (s * δ0 + τ) := by
      intro j hj
      have hj1 : j ≠ 1 := Finset.ne_of_mem_erase hj
      have hpos : 0 ≤ lam ^ j * (t.choose j : ℝ) := by positivity
      rw [one_pow, mul_one]
      rcases Nat.even_or_odd j with he | ho
      · rw [im_I_pow_even he]
        simp only [mul_zero, zero_mul, abs_zero]
        exact mul_nonneg hpos hB0
      · have h3 : 3 ≤ j := by
          obtain ⟨k, rfl⟩ := ho
          omega
        have h4 := hodd j ho h3
        have h5 := abs_im_I_pow j
        have h6 : |lam ^ j * (Complex.I ^ j).im * (t.choose j : ℝ) * A j| =
            lam ^ j * (t.choose j : ℝ) * (|(Complex.I ^ j).im| * |A j|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hlam0.le j),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (t.choose j))]
          ring
        rw [h6]
        apply mul_le_mul_of_nonneg_left _ hpos
        calc |(Complex.I ^ j).im| * |A j| ≤ 1 * |A j| :=
              mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
          _ ≤ s * δ0 + τ := by rw [one_mul]; exact h4
    refine le_trans (Finset.sum_le_sum h1) ?_
    have h2 : ∑ j ∈ (Finset.range (t + 1)).erase 1,
        lam ^ j * 1 ^ (t - j) * (t.choose j : ℝ) * (s * δ0 + τ) ≤
        ∑ j ∈ Finset.range (t + 1),
        lam ^ j * 1 ^ (t - j) * (t.choose j : ℝ) * (s * δ0 + τ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro j _ _
      rw [one_pow, mul_one]
      positivity
    refine le_trans h2 ?_
    rw [← Finset.sum_mul, ← add_pow]
    apply mul_le_mul_of_nonneg_right _ hB0
    calc (lam + 1) ^ t ≤ (Real.exp lam) ^ t :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) t
      _ = Real.exp (8 * s) := by rw [← Real.exp_nat_mul, mul_comm, ht2]
  -- conclusion
  have hmain : 8 * s * (1 - τ) ≤ 2 * s + Real.exp (8 * s) * (s * δ0 + τ) := by
    have h1 := (abs_le.mp hSle).2
    have h2 := (abs_le.mp hrest).1
    have h3 := mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ 8 * s)
    rw [hterm] at hSexp
    linarith
  have hδ : Real.exp (-10 * (s : ℝ)) ≤ δ0 := by
    by_contra hlt
    push_neg at hlt
    have e1 : Real.exp (8 * (s : ℝ)) * Real.exp (-10 * (s : ℝ)) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      linarith
    have e2 : Real.exp (8 * (s : ℝ)) * τ ≤ 1 := by
      rw [hτ, ← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      linarith
    have e3 : Real.exp (8 * (s : ℝ)) * δ0 ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hlt.le (Real.exp_pos _).le) e1
    have e4 := mul_le_mul_of_nonneg_left e3 (by linarith : (0 : ℝ) ≤ s)
    have e5 : Real.exp (8 * (s : ℝ)) * (s * δ0 + τ) =
        s * (Real.exp (8 * (s : ℝ)) * δ0) + Real.exp (8 * (s : ℝ)) * τ := by ring
    rw [e5] at hmain
    have e6 := mul_le_mul_of_nonneg_left hτ1 (by linarith : (0 : ℝ) ≤ s)
    nlinarith
  have hen : en E = δ0 * n ^ 3 := by
    rw [hδ0, cp_four, Finset.mul_sum, Finset.sum_mul]
    unfold en
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    change _ = n * (n⁻¹ * oneE E a * (n⁻¹ * oneE E b) * (n⁻¹ * oneE E d) *
      (n⁻¹ * oneE E (a + b + d))) * n ^ 3
    have hnn : n * n⁻¹ = 1 := mul_inv_cancel₀ hn0.ne'
    calc oneE E a * oneE E b * oneE E d * oneE E (a + b + d)
        = (n * n⁻¹) ^ 4 * (oneE E a * oneE E b * oneE E d * oneE E (a + b + d)) := by
          rw [hnn]; ring
      _ = _ := by ring
  rw [hen]
  exact mul_le_mul_of_nonneg_right hδ (by positivity)

end BinaryDPGap.Energy
