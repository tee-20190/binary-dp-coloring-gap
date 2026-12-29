module

public import BinaryDPGap.Definitions
public import BinaryDPGap.SmallExact
public import BinaryDPGap.FourierReduction
public import BinaryDPGap.RigidityAndPositivity
public import BinaryDPGap.IdempotentDecomp

@[expose] public section

/-!
# Main Theorems: Track A (Unconditional Elementary & Small Exact) & Track B (PFR Cubic)

The nine main declarations have the following mathematical dependencies.
  * **Track B (conditional on explicit `hPFR : PFRChar2`):**
    - `theorem2_fourier_cubic_gap`: Theorem 2 (`k ≤ C s³`),
    - `theorem1_dp_cubic_gap`: Theorem 1 (Bernshteyn–Kostochka conjecture & `k ≤ C s³`
      for all even `k ≥ 2`),
    - `corollary8_cnf_cubic_gap`: Corollary 8 (`k ≤ C (m - 2^k)³` for distinct-support
      `k`-CNFs at every `k ≥ 2` of either parity).
  * **Track A (elementary, without a `PFRChar2` parameter):**
    - `theorem6_elementary_fourier_log_gap`: Section 7 elementary `k ≤ exp(C s)`,
    - `theorem6_elementary_dp_divergence`: Unconditional resolution of Bernshteyn and
      Kostochka's unbounded-gap conjecture & Problem 1.19 (`s → ∞` along even `k`),
    - `theorem7_dp_excess_ge_two`: Theorem 7 part 1 (`m̃₂(k) ≥ 2^(k-1) + 2` for even `k ≥ 4`),
    - `theorem7_exact_k4`: Theorem 7 part 2 (`m̃₂(4) = 10`),
    - `corollary8_cnf_excess_ge_two`: Corollary 8 part 1 (`m̃₂'(k) ≥ 2^k + 2` for `k ≥ 2`),
    - `corollary8_exact_k2`: Corollary 8 part 2 (`m̃₂'(2) = 6`).
-/

namespace BinaryDPGap.MainTheorems

open BinaryDPGap.SmallExact
open BinaryDPGap.FourierReduction
open BinaryDPGap.RigidityAndPositivity
open BinaryDPGap.IdempotentDecomp

/-! ## Elementary log comparison helpers (0 `sorry`s) -/

private lemma log_two_mul_le_two_mul (s : ℝ) (hs : 1 ≤ s) :
    Real.log (2 * s) ≤ 2 * s := by
  have h1 : Real.log (2 * s) ≤ 2 * s - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

private lemma sq_log_two_mul_le_four_cube (s : ℝ) (hs : 1 ≤ s) :
    (Real.log (2 * s)) ^ 2 ≤ 4 * s ^ 3 := by
  have hlog_nonneg : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (2 * s) ≤ 2 * s := log_two_mul_le_two_mul s hs
  have hsq : (Real.log (2 * s)) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
  have hcube : (2 * s) ^ 2 ≤ 4 * s ^ 3 := by nlinarith
  exact le_trans hsq hcube

private lemma sq_log_two_mul_le_four_exp (s : ℝ) (hs : 1 ≤ s) :
    (Real.log (2 * s)) ^ 2 ≤ 4 * Real.exp (2 * s) := by
  have hlog_nonneg : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (2 * s) ≤ 2 * s := log_two_mul_le_two_mul s hs
  have hsq : (Real.log (2 * s)) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
  have hexp : 1 + s ≤ Real.exp s := by
    have := Real.add_one_le_exp s
    linarith
  have hexp_sq : (1 + s) ^ 2 ≤ Real.exp (2 * s) := by
    have h2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    nlinarith
  nlinarith

/-! ## Track B: Quantitative cubic gap (conditional on `hPFR : PFRChar2`) -/

/-- **Theorem 2 (Track B):** Sparsity at the highest Hamming weight of an integer-valued
    positive definite function on `B_k`. -/
theorem theorem2_fourier_cubic_gap (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N k s : ℕ} (hs : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → IsPosDef f → SupportedOnBall k f →
      f 0 = (s : ℝ) →
      2 ^ (k - 1) ≤ (topSupport k f).card →
      (k : ℝ) ≤ C * (s : ℝ) ^ 3 := by
  rcases proposition_3_1_grouped_decomp hPFR with ⟨C₀, hC₀, hdecomp⟩
  refine ⟨5200 * C₀ + 256, by linarith, ?_⟩
  intro N k s hs f hint hpd hball hf0 htop
  have hnorm : spectralNorm f ≤ (s : ℝ) := by
    rw [spectralNorm_eq_eval_zero_of_posDef hpd, hf0]
  rcases hdecomp hs f hint hnorm with ⟨ℓ, gd, _, _, hloss⟩
  have hs_real : (1 : ℝ) ≤ f 0 := by rw [hf0]; exact_mod_cast hs
  have hgap := gap_from_grouped_decomp hint hpd hball hs_real htop gd
  rw [hf0] at hgap
  have h1 : 5200 * extractionLoss gd ≤ (5200 * C₀ + 256) * (s : ℝ) ^ 3 := by
    have hs3 : (0 : ℝ) ≤ (s : ℝ) ^ 3 := by positivity
    nlinarith
  have h2 : 64 * (Real.log (2 * (s : ℝ))) ^ 2 ≤ (5200 * C₀ + 256) * (s : ℝ) ^ 3 := by
    have hsq := sq_log_two_mul_le_four_cube (s : ℝ) (by exact_mod_cast hs)
    have hs3 : (0 : ℝ) ≤ (s : ℝ) ^ 3 := by positivity
    nlinarith
  exact le_trans hgap (max_le h1 h2)

/-- **Theorem 1 (Track B):** For every even `k ≥ 2` and every non-2-DP-colourable
    `k`-uniform hypergraph with `m` distinct edges, `s = m - 2^(k-1)` satisfies
    `s ≥ 1` and `k ≤ C s³` (proving Bernshteyn & Kostochka's conjecture). -/
theorem theorem1_dp_cubic_gap (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m : ℕ}, 2 ≤ k → Even k → CanAntipodalCover k m →
      2 ^ (k - 1) < m ∧ (k : ℝ) ≤ C * ((m - 2 ^ (k - 1) : ℕ) : ℝ) ^ 3 := by
  rcases theorem2_fourier_cubic_gap hPFR with ⟨C, hC, hthm2⟩
  refine ⟨C, hC, ?_⟩
  intro k m hk heven hcov
  rcases hcov with ⟨N, H, hcard, hunif, u, hc⟩
  rcases antipodal_fourier_reduction hk heven H hcard hunif u hc with
    ⟨f, hint, hpd, hball, hf0, hgt, _, htop_card, _⟩
  refine ⟨hgt, ?_⟩
  set s : ℕ := m - 2 ^ (k - 1)
  have hs : 1 ≤ s := by omega
  have hf0_s : f 0 = (s : ℝ) := by
    dsimp only [s]
    rw [hf0, Nat.cast_sub (by omega : 2 ^ (k - 1) ≤ m)]
    push_cast
    rfl
  have htop_ge : 2 ^ (k - 1) ≤ (topSupport k f).card := by omega
  exact hthm2 hs f hint hpd hball hf0_s htop_ge

/-- **Corollary 8 (Track B, cubic rate):** Any unsatisfiable distinct-support Boolean
    `k`-CNF (`k ≥ 2`, either parity) with `m` clauses satisfies `2^k + 2 ≤ m` and
    `k ≤ C (m - 2^k)³`. -/
theorem corollary8_cnf_cubic_gap (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m : ℕ}, 2 ≤ k → CanUnaryCover k m →
      2 ^ k + 2 ≤ m ∧ (k : ℝ) ≤ C * ((m - 2 ^ k : ℕ) : ℝ) ^ 3 := by
  rcases theorem2_fourier_cubic_gap hPFR with ⟨C, hC, hthm2⟩
  refine ⟨C, hC, ?_⟩
  intro k m hk hcov
  have hge2 := unary_cover_ge_add_two hk hcov
  rcases hcov with ⟨N, H, hcard, hunif, u, hc⟩
  rcases unary_fourier_reduction hk H hcard hunif u hc with
    ⟨f, hint, hpd, hball, hf0, hgt, htop_card, _⟩
  refine ⟨hge2, ?_⟩
  set s : ℕ := m - 2 ^ k
  have hs : 1 ≤ s := by omega
  have hf0_s : f 0 = (s : ℝ) := by
    dsimp only [s]
    rw [hf0, Nat.cast_sub (by omega : 2 ^ k ≤ m)]
    push_cast
    rfl
  have htop_ge : 2 ^ (k - 1) ≤ (topSupport k f).card := by
    have hpow : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact hthm2 hs f hint hpd hball hf0_s htop_ge

/-! ## Track A: Unconditional PFR-free elementary divergence & exact small values -/

/-- **Theorem 6 (Track A, PFR-free):** Elementary Fourier top-layer bound `k ≤ exp(C s)`
    without using `[GGMT]`. -/
theorem theorem6_elementary_fourier_log_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ {N k s : ℕ} (hs : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → IsPosDef f → SupportedOnBall k f →
      f 0 = (s : ℝ) →
      2 ^ (k - 1) ≤ (topSupport k f).card →
      (k : ℝ) ≤ Real.exp (C * (s : ℝ)) := by
  rcases elementary_grouped_decomp with ⟨C₀, hC₀, hdecomp⟩
  refine ⟨C₀ + 12, by linarith, ?_⟩
  intro N k s hs f hint hpd hball hf0 htop
  have hnorm : spectralNorm f ≤ (s : ℝ) := by
    rw [spectralNorm_eq_eval_zero_of_posDef hpd, hf0]
  rcases hdecomp hs f hint hnorm with ⟨ℓ, gd, _, hloss⟩
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hf0_ge : (1 : ℝ) ≤ f 0 := by rw [hf0]; exact hs_real
  have hgap := gap_from_grouped_decomp hint hpd hball hf0_ge htop gd
  rw [hf0] at hgap
  have hexp_12 : (5200 : ℝ) ≤ Real.exp (12 * (s : ℝ)) := by
    have h12s : (12 : ℝ) ≤ 12 * (s : ℝ) := by linarith
    have h5200 : (5200 : ℝ) ≤ Real.exp 12 := by
      -- Since `exp(1) ≥ 2`, `exp(12) = exp(1)^12 ≥ 2^12 = 4096`; use `2.5 ≤ exp(1)`:
      -- `1 + 1 + 1/2 = 2.5 ≤ exp 1` from `Real.sum_le_exp_of_nonneg` or `2^12` vs `12`:
      -- Better: `(1 + 1)^12` isn't ≥ 5200, use `(1 + 1/2)^24`? Even simpler:
      -- `exp(12) = exp(2)^6 ≥ (1 + 2 + 2)^6 = 5^6 = 15625 ≥ 5200`!
      -- Use `1 + x ≤ exp x` at `x = 12/12`: `(1 + 1)^12 = 4096`, at `x = 12/24 = 1/2`:
      -- `(3/2)^24 = 16834.11... ≥ 5200`!
      have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ)
        linarith
      have hpow24 : (3 / 2 : ℝ) ^ 24 ≤ (Real.exp (1 / 2)) ^ 24 :=
        pow_le_pow_left₀ (by norm_num) hhalf 24
      have hexp24 : (Real.exp (1 / 2 : ℝ)) ^ 24 = Real.exp 12 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hnum : (5200 : ℝ) ≤ (3 / 2 : ℝ) ^ 24 := by norm_num
      linarith
    exact le_trans h5200 (Real.exp_le_exp.mpr h12s)
  have h1 : 5200 * extractionLoss gd ≤ Real.exp ((C₀ + 12) * (s : ℝ)) := by
    have hsplit : Real.exp ((C₀ + 12) * (s : ℝ)) =
        Real.exp (12 * (s : ℝ)) * Real.exp (C₀ * (s : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hloss_nonneg : 0 ≤ extractionLoss gd := by
      have := one_le_extractionLoss gd; linarith
    exact mul_le_mul hexp_12 hloss hloss_nonneg (Real.exp_pos _).le
  have h2 : 64 * (Real.log (2 * (s : ℝ))) ^ 2 ≤ Real.exp ((C₀ + 12) * (s : ℝ)) := by
    have hsq := sq_log_two_mul_le_four_exp (s : ℝ) hs_real
    have h256 : (256 : ℝ) * Real.exp (2 * (s : ℝ)) ≤ Real.exp ((C₀ + 12) * (s : ℝ)) := by
      have h256_le : (256 : ℝ) ≤ Real.exp (10 * (s : ℝ)) := by
        have h10s : (10 : ℝ) ≤ 10 * (s : ℝ) := by linarith
        have h256_e : (256 : ℝ) ≤ Real.exp 10 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          have hp : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
          have he : (Real.exp 1) ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
          have hn : (256 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
          linarith
        exact le_trans h256_e (Real.exp_le_exp.mpr h10s)
      have h12_le : Real.exp (10 * (s : ℝ)) * Real.exp (2 * (s : ℝ)) ≤
          Real.exp ((C₀ + 12) * (s : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_right h256_le (Real.exp_pos _).le) h12_le
    linarith
  exact le_trans hgap (max_le h1 h2)

/-- **Theorem 6 (Track A, unconditional resolution of Bernshteyn–Kostochka's conjecture):**
    Without using `[GGMT]`, the excess `m - 2^(k-1)` tends to infinity along even `k`. -/
theorem theorem6_elementary_dp_divergence :
    ∀ M : ℕ, ∃ k₀ : ℕ, ∀ {k m : ℕ}, k₀ ≤ k → Even k → CanAntipodalCover k m →
      2 ^ (k - 1) + M ≤ m := by
  rcases theorem6_elementary_fourier_log_gap with ⟨C, hC, hthm6⟩
  intro M
  refine ⟨max 2 (Nat.ceil (Real.exp (C * (M : ℝ))) + 1), ?_⟩
  intro k m hk heven hcov
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  rcases hcov with ⟨N, H, hcard, hunif, u, hc⟩
  rcases antipodal_fourier_reduction hk2 heven H hcard hunif u hc with
    ⟨f, hint, hpd, hball, hf0, hgt, _, htop_card, _⟩
  set s : ℕ := m - 2 ^ (k - 1)
  have hs : 1 ≤ s := by omega
  have hf0_s : f 0 = (s : ℝ) := by
    dsimp only [s]
    rw [hf0, Nat.cast_sub (by omega : 2 ^ (k - 1) ≤ m)]
    push_cast
    rfl
  have htop_ge : 2 ^ (k - 1) ≤ (topSupport k f).card := by omega
  have hk_le : (k : ℝ) ≤ Real.exp (C * (s : ℝ)) :=
    hthm6 hs f hint hpd hball hf0_s htop_ge
  by_contra hlt
  have hs_lt : s < M := by omega
  have hs_le_real : (s : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs_lt.le
  have hexp_le : Real.exp (C * (s : ℝ)) ≤ Real.exp (C * (M : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le_real hC.le)
  have hk_gt : Real.exp (C * (M : ℝ)) < (k : ℝ) := by
    have hk_ceil : Nat.ceil (Real.exp (C * (M : ℝ))) + 1 ≤ k := le_trans (le_max_right _ _) hk
    have hceil_ge : Real.exp (C * (M : ℝ)) ≤ (Nat.ceil (Real.exp (C * (M : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have hk_cast : (Nat.ceil (Real.exp (C * (M : ℝ))) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast hk_ceil
    linarith
  linarith

/-- **Theorem 7, Part 1 (Track A):** For every even `k ≥ 4`, any non-2-DP-colourable
    `k`-uniform hypergraph has at least `2^(k-1) + 2` edges. -/
theorem theorem7_dp_excess_ge_two {k m : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (h : CanAntipodalCover k m) : 2 ^ (k - 1) + 2 ≤ m :=
  antipodal_cover_ge_add_two heven hk h

/-- **Theorem 7, Part 2 (Track A):** Exact value `m̃₂(4) = 10`. -/
theorem theorem7_exact_k4 :
    CanAntipodalCover 4 10 ∧ (∀ m : ℕ, CanAntipodalCover 4 m → 10 ≤ m) ∧ mTilde2 4 = 10 := by
  have hub : CanAntipodalCover 4 10 := bk10_canAntipodalCover
  have hlb : ∀ m : ℕ, CanAntipodalCover 4 m → 10 ≤ m := by
    intro m hm
    have h := theorem7_dp_excess_ge_two ⟨2, rfl⟩ (by omega) hm
    norm_num at h
    exact h
  refine ⟨hub, hlb, ?_⟩
  exact le_antisymm (mTilde2_le_of_canCover hub) (le_mTilde2_of_forall hub hlb)

/-- **Corollary 8, Part 1 (Track A):** For every `k ≥ 2`, any unsatisfiable distinct-support
    Boolean `k`-CNF has at least `2^k + 2` clauses. -/
theorem corollary8_cnf_excess_ge_two {k m : ℕ} (hk : 2 ≤ k)
    (h : CanUnaryCover k m) : 2 ^ k + 2 ≤ m :=
  unary_cover_ge_add_two hk h

/-- **Corollary 8, Part 2 (Track A):** Exact value `m̃₂'(2) = 6`. -/
theorem corollary8_exact_k2 :
    CanUnaryCover 2 6 ∧ (∀ m : ℕ, CanUnaryCover 2 m → 6 ≤ m) ∧ mTilde2Prime 2 = 6 := by
  have hub : CanUnaryCover 2 6 := cnf6_canUnaryCover
  have hlb : ∀ m : ℕ, CanUnaryCover 2 m → 6 ≤ m := by
    intro m hm
    have h := corollary8_cnf_excess_ge_two (by omega) hm
    norm_num at h
    exact h
  refine ⟨hub, hlb, ?_⟩
  exact le_antisymm (mTilde2Prime_le_of_canCover hub) (le_mTilde2Prime_of_forall hub hlb)

end BinaryDPGap.MainTheorems
