module

public import BinaryDPGap.HarmonicTools
public import BinaryDPGap.Positivity

@[expose] public section

/-!
# Lemma 4 (Section 4): rigidity of a large top layer

The proof follows Section 4 of the paper; the final Hoeffding union bound is replaced by an
equivalent exponential-moment argument, which gives a slightly better constant.
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.TopLayer

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools BinaryDPGap.Positivity

variable {N : ℕ}

lemma bit_injective : Function.Injective (bit : Fin N → Cube N) := by
  intro i j h
  by_contra hne
  have h1 := congr_fun h i
  rw [bit_self, bit_ne hne] at h1
  exact one_ne_zero h1

lemma weight_bit (i : Fin N) : hammingWeight (bit i : Cube N) = 1 := by
  have h : (bit i : Cube N) = ind {i} := by
    ext j; simp [bit, ind]
  rw [h, hammingWeight_ind, Finset.card_singleton]

lemma weight_eq_zero {x : Cube N} (h : hammingWeight x = 0) : x = 0 := by
  apply supp_injective
  rw [← card_supp, Finset.card_eq_zero] at h
  rw [h]; ext i; simp [mem_supp]

/-- A systematic frame of a subspace: information set `S`, rows `T j`, and encoder `φ`. -/
lemma exists_frame (H : Submodule (ZMod 2) (Cube N)) :
    ∃ (S : Finset (Fin N)) (T : Fin N → Cube N) (φ : Cube N →ₗ[ZMod 2] Cube N),
      (∀ u, φ u ∈ H) ∧ (∀ u j, φ u j = dotMod2 u (T j)) ∧
      (∀ h ∈ H, ∀ j, h j = dotMod2 h (T j)) ∧ (∀ i ∈ S, T i = bit i) ∧
      (∀ j i, T j i ≠ 0 → i ∈ S) ∧
      (∀ g : Cube N, ∃ h ∈ H, ∀ i ∈ S, h i = g i) ∧
      Module.finrank (ZMod 2) H = S.card := by
  obtain ⟨S, hsurj, hinj⟩ := info_set H
  choose E hEH hE using fun i : Fin N => hsurj (bit i)
  let φ : Cube N →ₗ[ZMod 2] Cube N :=
    { toFun := fun u => ∑ i ∈ S, u i • E i
      map_add' := by
        intro u v
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let T : Fin N → Cube N := fun j i => if i ∈ S then E i j else 0
  have hφ : ∀ u j, φ u j = dotMod2 u (T j) := by
    intro u j
    have h1 : φ u j = ∑ i ∈ S, u i * E i j := by
      change (∑ i ∈ S, u i • E i) j = _
      rw [Finset.sum_apply]
      rfl
    rw [h1]
    simp only [dotMod2, T, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hTS : ∀ i ∈ S, T i = bit i := by
    intro i hi
    funext j
    simp only [T, bit]
    by_cases hj : j ∈ S
    · rw [if_pos hj, hE j i hi]
      simp only [bit, eq_comm]
    · rw [if_neg hj, if_neg]
      rintro rfl; exact hj hi
  have hφS : ∀ u, ∀ i ∈ S, φ u i = u i := by
    intro u i hi
    rw [hφ, hTS i hi, dot_bit]
  have hφH : ∀ u, φ u ∈ H := fun u => H.sum_mem fun i _ => H.smul_mem _ (hEH i)
  refine ⟨S, T, φ, hφH, hφ, ?_, hTS, ?_, hsurj, ?_⟩
  · intro h hh j
    have h0 : h - φ h = 0 := by
      apply hinj _ (H.sub_mem hh (hφH h))
      intro i hi
      rw [Pi.sub_apply, hφS h i hi, sub_self]
    have h1 : h = φ h := sub_eq_zero.mp h0
    rw [← hφ, ← h1]
  · intro j i hji
    by_contra hi
    exact hji (if_neg hi)
  · have h1 := card_eq_of_info_set H S hsurj hinj
    rw [card_eq_pts, pts_card_eq_pow] at h1
    exact Nat.pow_right_injective (le_refl 2) h1

/-! ## Biased expectation -/

/-- Product measure with `P(u_i = 1) = 1/4`. -/
noncomputable def om (u : Cube N) : ℝ := ∏ i, if u i = 0 then (3 / 4 : ℝ) else 1 / 4

lemma om_nonneg (u : Cube N) : 0 ≤ om u := by
  unfold om
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> norm_num

lemma om_chi (v : Cube N) : ∑ u : Cube N, om u * chi u v = (1 / 2 : ℝ) ^ hammingWeight v := by
  have h1 : ∀ u : Cube N, om u * chi u v =
      ∏ i, ((if u i = 0 then (3 / 4 : ℝ) else 1 / 4) * sgn (u i * v i)) := by
    intro u
    rw [chi_eq_prod, om, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (ZMod 2)))
    (fun i a => (if a = 0 then (3 / 4 : ℝ) else 1 / 4) * sgn (a * v i))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ i, ∑ a : ZMod 2, (if a = 0 then (3 / 4 : ℝ) else 1 / 4) * sgn (a * v i) =
      if i ∈ supp v then 1 / 2 else 1 := by
    intro i
    rw [sum_zmod2, if_pos rfl, if_neg one_ne_zero, zero_mul, one_mul, sgn_zero]
    rcases zmod2_cases (v i) with h | h
    · rw [if_neg (by rw [mem_supp]; simp [h]), h, sgn_zero]; norm_num
    · rw [if_pos (by rw [mem_supp]; simp [h]), h, sgn_one]; norm_num
  simp_rw [h3]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, card_supp]

lemma om_sum : ∑ u : Cube N, om u = 1 := by
  have h := om_chi (0 : Cube N)
  simpa [chi_zero_right, hammingWeight_zero] using h

/-- Coordinate indicator of `α + h` written with characters. -/
lemma weight_shift (α h : Cube N) :
    (hammingWeight (α + h) : ℝ) = ∑ j, (1 - chi α (bit j) * chi h (bit j)) / 2 := by
  rw [weight_real]
  apply Finset.sum_congr rfl
  intro j _
  rw [chi_add_left]

lemma biased_weight {k : ℕ} (α : Cube N) (T : Fin N → Cube N) (φ : Cube N → Cube N)
    (hφ : ∀ u j, φ u j = dotMod2 u (T j)) (hk : ∀ u, hammingWeight (α + φ u) ≤ k) :
    ∑ j, (1 - chi α (bit j) * (1 / 2 : ℝ) ^ hammingWeight (T j)) / 2 ≤ (k : ℝ) := by
  have h1 : ∑ u : Cube N, om u * (hammingWeight (α + φ u) : ℝ) ≤ (k : ℝ) := by
    calc ∑ u : Cube N, om u * (hammingWeight (α + φ u) : ℝ)
        ≤ ∑ u : Cube N, om u * (k : ℝ) := by
          apply Finset.sum_le_sum
          intro u _
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk u) (om_nonneg u)
      _ = k := by rw [← Finset.sum_mul, om_sum, one_mul]
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∀ u : Cube N, om u * (hammingWeight (α + φ u) : ℝ) =
      ∑ j, (1 / 2 * om u - 1 / 2 * chi α (bit j) * (om u * chi u (T j))) := by
    intro u
    rw [weight_shift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h3 : chi (φ u) (bit j) = chi u (T j) := by
      rw [chi_bit, hφ, chi_eq_sgn]
    rw [h3]; ring
  rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, om_sum, om_chi]
  ring

lemma sum_mem_ind (X : Finset (Fin N)) : ∑ j, (if j ∈ X then (1 : ℝ) else 0) = X.card := by
  simp

lemma chi_bit_one {α : Cube N} {i : Fin N} (h : α i = 1) : chi α (bit i) = -1 := by
  rw [chi_bit, h, sgn_one]

lemma chi_bit_zero {α : Cube N} {i : Fin N} (h : α i = 0) : chi α (bit i) = 1 := by
  rw [chi_bit, h, sgn_zero]

/-! ## Rank step -/

/-- Few nonzero rows are linearly dependent on the others. -/
lemma rank_step {k : ℕ} (H : Submodule (ZMod 2) (Cube N)) (S : Finset (Fin N))
    (T : Fin N → Cube N) (φ : Cube N → Cube N) (hφH : ∀ u, φ u ∈ H)
    (hφ : ∀ u j, φ u j = dotMod2 u (T j)) (hrow : ∀ h ∈ H, ∀ j, h j = dotMod2 h (T j))
    (hdim : Module.finrank (ZMod 2) H = S.card)
    (α : Cube N) (hα : ∀ i ∈ S, α i = 1) (hball : ∀ h ∈ H, hammingWeight (α + h) ≤ k)
    (R : Finset (Fin N)) (hR : ∀ j, j ∈ R ↔ j ∉ S ∧ T j ≠ 0) :
    ∃ Λ ⊆ R.image bit, Indep H Λ ∧ R.card + 2 * S.card ≤ Λ.card + 2 * k := by
  obtain ⟨Λ, hΛR, hΛi, hΛm⟩ := exists_indep H (R.image bit)
  refine ⟨Λ, hΛR, hΛi, ?_⟩
  set H0 := cut H (R.image bit) with hH0
  obtain ⟨S0, hs0, hi0⟩ := info_set H0
  have hH0R : ∀ h ∈ H0, ∀ j ∈ R, h j = 0 := by
    intro h hh j hj
    have := hh.2 (bit j) (Finset.mem_image_of_mem _ hj)
    rwa [dot_bit] at this
  have hS0S : S0 ⊆ S := by
    intro i hi
    by_contra hiS
    obtain ⟨h, hh, hag⟩ := hs0 (fun _ => 1)
    have h1 : h i = 1 := hag i hi
    have h2 : h i = 0 := by
      by_cases hT : T i = 0
      · rw [hrow h hh.1 i, hT, dotMod2_zero_right]
      · exact hH0R h hh i ((hR i).mpr ⟨hiS, hT⟩)
    rw [h1] at h2
    exact one_ne_zero h2
  have hcard : S.card ≤ Λ.card + S0.card := by
    have h1 := finrank_le_cut H (Λ ∪ S0.image bit)
    have h2 : cut H (Λ ∪ S0.image bit) = ⊥ := by
      rw [eq_bot_iff]
      intro h hh
      rw [Submodule.mem_bot]
      obtain ⟨hhH, hv⟩ := mem_cut.mp hh
      have h3 : h ∈ H0 := mem_cut.mpr ⟨hhH, hΛm h hhH fun γ hγ =>
        hv γ (Finset.mem_union_left _ hγ)⟩
      apply hi0 h h3
      intro i hi
      have := hv (bit i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
      rwa [dot_bit] at this
    rw [h2, finrank_bot, hdim, zero_add] at h1
    refine le_trans h1 (le_trans (Finset.card_union_le _ _) ?_)
    exact Nat.add_le_add_left Finset.card_image_le _
  set H1 := cut H (S0.image bit) with hH1
  set c : ℝ := ((pts H1).card : ℝ) with hc
  have hc0 : 0 < c := pts_card_pos H1
  have hH1S : ∀ h ∈ H1, ∀ i ∈ S0, h i = 0 := by
    intro h hh i hi
    have := hh.2 (bit i) (Finset.mem_image_of_mem _ hi)
    rwa [dot_bit] at this
  have havg : ∑ j, (c - chi α (bit j) * ∑ h ∈ pts H1, chi h (bit j)) / 2 ≤ c * k := by
    have h1 : ∑ h ∈ pts H1, (hammingWeight (α + h) : ℝ) ≤ c * k := by
      calc ∑ h ∈ pts H1, (hammingWeight (α + h) : ℝ) ≤ ∑ _h ∈ pts H1, (k : ℝ) := by
            apply Finset.sum_le_sum
            intro h hh
            exact_mod_cast hball h (mem_pts.mp hh).1
        _ = c * k := by rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) h1
    simp_rw [weight_shift]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hpoint : ∀ j : Fin N, c * (1 / 2 * (if j ∈ S then (1 : ℝ) else 0) +
      1 / 2 * (if j ∈ S0 then (1 : ℝ) else 0) + 1 / 2 * (if j ∈ R then (1 : ℝ) else 0)) ≤
      (c - chi α (bit j) * ∑ h ∈ pts H1, chi h (bit j)) / 2 := by
    intro j
    rw [sum_pts_chi, ← hc]
    by_cases hjS : j ∈ S
    · have hjR : j ∉ R := fun h => ((hR j).mp h).1 hjS
      rw [if_pos hjS, if_neg hjR, chi_bit_one (hα j hjS)]
      by_cases hj0 : j ∈ S0
      · have hp : (bit j : Cube N) ∈ perp H1 := by
          rw [mem_perp]
          intro h hh
          rw [dot_bit]; exact hH1S h hh j hj0
        rw [if_pos hj0, if_pos hp]
        linarith
      · rw [if_neg hj0]
        by_cases hp : (bit j : Cube N) ∈ perp H1
        · rw [if_pos hp]; linarith
        · rw [if_neg hp]; linarith
    · have hj0 : j ∉ S0 := fun h => hjS (hS0S h)
      rw [if_neg hjS, if_neg hj0]
      by_cases hjR : j ∈ R
      · have hp : (bit j : Cube N) ∉ perp H1 := by
          intro hp
          rw [mem_perp] at hp
          have hT := ((hR j).mp hjR).2
          have hex : ∃ i, T j i ≠ 0 := by
            by_contra hall
            push_neg at hall
            exact hT (funext hall)
          obtain ⟨i, hi⟩ := hex
          obtain ⟨h0, hh0, hag⟩ := hs0 (φ (bit i))
          have hmem : φ (bit i) + h0 ∈ H1 := by
            refine mem_cut.mpr ⟨H.add_mem (hφH _) hh0.1, ?_⟩
            intro γ hγ
            obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hγ
            rw [dot_bit, Pi.add_apply, hag l hl]
            exact congr_fun (cube_add_self (φ (bit i))) l
          have h1 := hp _ hmem
          rw [dot_bit, Pi.add_apply, hH0R h0 hh0 j hjR, add_zero, hφ, dotMod2_comm, dot_bit] at h1
          exact hi h1
        rw [if_pos hjR, if_neg hp]
        linarith
      · rw [if_neg hjR]
        have h1 : chi α (bit j) * (if (bit j : Cube N) ∈ perp H1 then c else 0) ≤ c := by
          rcases chi_cases α (bit j) with h | h <;> rw [h] <;> split_ifs <;> linarith
        linarith
  have hsum := le_trans (Finset.sum_le_sum fun j _ => hpoint j) havg
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_mem_ind, sum_mem_ind, sum_mem_ind] at hsum
  have h3 := le_of_mul_le_mul_left hsum hc0
  have h4 : (S.card : ℝ) + S0.card + R.card ≤ 2 * k := by linarith
  have h5 : S.card + S0.card + R.card ≤ 2 * k := by exact_mod_cast h4
  omega

/-! ## Exponential moment step -/

lemma chernoff (H : Submodule (ZMod 2) (Cube N)) (β : Cube N → ℝ)
    (hβ : ∀ γ, β γ = 1 ∨ β γ = -1) (ΛP ΛB : Finset (Cube N)) (hP : Indep H ΛP)
    (hB : Indep H ΛB) (hcard : ΛB.card ≤ ΛP.card) (Top : Finset (Cube N)) (hTop : Top ⊆ pts H)
    (v : ℝ) (hv : ∀ h ∈ Top, v ≤ ∑ γ ∈ ΛP, β γ * chi h γ + ∑ γ ∈ ΛB, β γ * chi h γ) :
    (Top.card : ℝ) * Real.exp (v / 12) ≤
      ((pts H).card : ℝ) * Real.exp ((ΛP.card : ℝ) / 72) := by
  set G1 : Cube N → ℝ := fun h => ∑ γ ∈ ΛP, β γ * chi h γ with hG1
  set G2 : Cube N → ℝ := fun h => ∑ γ ∈ ΛB, β γ * chi h γ with hG2
  have h1 : ∀ h ∈ Top, Real.exp (v / 12) ≤
      (Real.exp (1 / 6 * G1 h) + Real.exp (1 / 6 * G2 h)) / 2 := by
    intro h hh
    have e1 : Real.exp (v / 12) ≤ Real.exp (1 / 12 * G1 h) * Real.exp (1 / 12 * G2 h) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := hv h hh
      linarith
    have e2 : Real.exp (1 / 6 * G1 h) = Real.exp (1 / 12 * G1 h) * Real.exp (1 / 12 * G1 h) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (1 / 6 * G2 h) = Real.exp (1 / 12 * G2 h) * Real.exp (1 / 12 * G2 h) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2, e3]
    nlinarith [sq_nonneg (Real.exp (1 / 12 * G1 h) - Real.exp (1 / 12 * G2 h))]
  have hcp : (1 : ℝ) ≤ Real.cosh (1 / 6) := Real.one_le_cosh _
  have hc72 : Real.cosh (1 / 6) ^ ΛP.card ≤ Real.exp ((ΛP.card : ℝ) / 72) := by
    calc Real.cosh (1 / 6) ^ ΛP.card ≤ (Real.exp ((1 / 6) ^ 2 / 2)) ^ ΛP.card :=
          pow_le_pow_left₀ (by linarith) (Real.cosh_le_exp_half_sq _) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc (Top.card : ℝ) * Real.exp (v / 12) = ∑ _h ∈ Top, Real.exp (v / 12) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ Top, (Real.exp (1 / 6 * G1 h) + Real.exp (1 / 6 * G2 h)) / 2 :=
        Finset.sum_le_sum h1
    _ ≤ ∑ h ∈ pts H, (Real.exp (1 / 6 * G1 h) + Real.exp (1 / 6 * G2 h)) / 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hTop
        intro h _ _
        positivity
    _ = ((pts H).card : ℝ) *
        ((Real.cosh (1 / 6) ^ ΛP.card + Real.cosh (1 / 6) ^ ΛB.card) / 2) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, mgf H (1 / 6) β hβ ΛP hP,
          mgf H (1 / 6) β hβ ΛB hB]
        ring
    _ ≤ ((pts H).card : ℝ) * Real.exp ((ΛP.card : ℝ) / 72) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have := pow_le_pow_right₀ hcp hcard
        linarith

/-! ## The duplicate-pair parameterization -/

lemma dup_map (H : Submodule (ZMod 2) (Cube N)) (S I : Finset (Fin N)) (hIS : I ⊆ S)
    (T : Fin N → Cube N) (φ : Cube N →ₗ[ZMod 2] Cube N) (hφH : ∀ u, φ u ∈ H)
    (hφ : ∀ u j, φ u j = dotMod2 u (T j)) (hTS : ∀ i ∈ S, T i = bit i)
    (jf : Fin N → Fin N) (hj1 : ∀ i ∈ I, jf i ∉ S) (hj2 : ∀ i ∈ I, T (jf i) = bit i) :
    ∃ L : Cube I.card →ₗ[ZMod 2] Cube N, (∀ x, L x ∈ H) ∧
      (∀ x, 2 * hammingWeight x ≤ hammingWeight (L x)) := by
  let ψ : Cube I.card →ₗ[ZMod 2] Cube N :=
    { toFun := fun x i => if h : i ∈ I then x (I.equivFin ⟨i, h⟩) else 0
      map_add' := by
        intro x y; funext i
        by_cases h : i ∈ I <;> simp [h]
      map_smul' := by
        intro c x; funext i
        by_cases h : i ∈ I <;> simp [h] }
  let e : Fin I.card → Fin N := fun m => (I.equivFin.symm m).1
  have heI : ∀ m, e m ∈ I := fun m => (I.equivFin.symm m).2
  have he : Function.Injective e := by
    intro m m' h
    exact I.equivFin.symm.injective (Subtype.ext h)
  have hψ : ∀ x m, ψ x (e m) = x m := by
    intro x m
    change (if h : e m ∈ I then x (I.equivFin ⟨e m, h⟩) else 0) = x m
    rw [dif_pos (heI m)]
    congr 1
    exact I.equivFin.apply_symm_apply m
  refine ⟨φ.comp ψ, fun x => hφH _, ?_⟩
  intro x
  have h1 : ∀ m, φ (ψ x) (e m) = x m := by
    intro m
    rw [hφ, hTS _ (hIS (heI m)), dot_bit, hψ]
  have h2 : ∀ m, φ (ψ x) (jf (e m)) = x m := by
    intro m
    rw [hφ, hj2 _ (heI m), dot_bit, hψ]
  have hje : Function.Injective (fun m => jf (e m)) := by
    intro m m' h
    apply he
    apply bit_injective
    rw [← hj2 _ (heI m), ← hj2 _ (heI m')]
    exact congrArg T h
  have hdisj : Disjoint ((supp x).image e) ((supp x).image fun m => jf (e m)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨m', _, h⟩ := Finset.mem_image.mp hi'
    exact hj1 _ (heI m') (h ▸ hIS (heI m))
  have hsub : (supp x).image e ∪ ((supp x).image fun m => jf (e m)) ⊆ supp (φ (ψ x)) := by
    intro i hi
    rw [mem_supp]
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
      rw [h1]; exact mem_supp.mp hm
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
      rw [h2]; exact mem_supp.mp hm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ he,
    Finset.card_image_of_injective _ hje, card_supp, card_supp] at hc
  change 2 * hammingWeight x ≤ hammingWeight (φ (ψ x))
  omega

/-! ## Assembly -/

theorem rigidity_norm {k : ℕ} (H : Submodule (ZMod 2) (Cube N)) (S : Finset (Fin N))
    (T : Fin N → Cube N) (φ : Cube N →ₗ[ZMod 2] Cube N) (hφH : ∀ u, φ u ∈ H)
    (hφ : ∀ u j, φ u j = dotMod2 u (T j)) (hrow : ∀ h ∈ H, ∀ j, h j = dotMod2 h (T j))
    (hTS : ∀ i ∈ S, T i = bit i) (hTsupp : ∀ j i, T j i ≠ 0 → i ∈ S)
    (hsurj : ∀ g : Cube N, ∃ h ∈ H, ∀ i ∈ S, h i = g i)
    (hdim : Module.finrank (ZMod 2) H = S.card)
    (α : Cube N) (hα : ∀ i ∈ S, α i = 1) (hball : ∀ h ∈ H, hammingWeight (α + h) ≤ k)
    {D : ℝ} (hD : 1 ≤ D)
    (htop : (2 : ℝ) ^ ((k : ℝ) - D) ≤
      (((pts H).filter fun h => hammingWeight (α + h) = k).card : ℝ)) :
    ∃ I : Finset (Fin N), I ⊆ S ∧ S.card ≤ k ∧ (k : ℝ) - 1300 * D ≤ (I.card : ℝ) ∧
      ∃ jf : Fin N → Fin N, (∀ i ∈ I, jf i ∉ S) ∧ (∀ i ∈ I, T (jf i) = bit i) := by
  set n := S.card with hn
  let bs : Finset (Fin N) := Finset.univ.filter fun j => j ∉ S ∧ α j ≠ 0
  let R1 : Finset (Fin N) := Finset.univ.filter fun j => j ∉ S ∧ hammingWeight (T j) = 1
  let R2 : Finset (Fin N) := Finset.univ.filter fun j =>
    j ∉ S ∧ T j ≠ 0 ∧ hammingWeight (T j) ≠ 1
  let R : Finset (Fin N) := Finset.univ.filter fun j => j ∉ S ∧ T j ≠ 0
  have mbs : ∀ j, j ∈ bs ↔ j ∉ S ∧ α j ≠ 0 := by intro j; simp [bs]
  have mR1 : ∀ j, j ∈ R1 ↔ j ∉ S ∧ hammingWeight (T j) = 1 := by intro j; simp [R1]
  have mR2 : ∀ j, j ∈ R2 ↔ j ∉ S ∧ T j ≠ 0 ∧ hammingWeight (T j) ≠ 1 := by intro j; simp [R2]
  have mR : ∀ j, j ∈ R ↔ j ∉ S ∧ T j ≠ 0 := by intro j; simp [R]
  have hT1 : ∀ j, hammingWeight (T j) = 1 → T j ≠ 0 := by
    intro j h h0
    rw [h0, hammingWeight_zero] at h
    omega
  have hR12 : R.card = R1.card + R2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      rw [Finset.mem_union, mR, mR1, mR2]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : hammingWeight (T j) = 1
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h2, h⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
        · exact ⟨h1, hT1 j h2⟩
        · exact ⟨h1, h2⟩
    · rw [Finset.disjoint_left]
      intro j h1 h2
      exact ((mR2 j).mp h2).2.2 ((mR1 j).mp h1).2
  -- weight of `α`
  have hb : n + bs.card ≤ k := by
    have h1 := hball 0 H.zero_mem
    rw [add_zero, ← card_supp] at h1
    refine le_trans ?_ h1
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro j hj
      rw [mem_supp]
      rcases Finset.mem_union.mp hj with h | h
      · rw [hα j h]; exact one_ne_zero
      · exact ((mbs j).mp h).2
    · rw [Finset.disjoint_left]
      intro j h1 h2
      exact ((mbs j).mp h2).1 h1
  -- biased expectation
  have hbias : 3 / 4 * (n : ℝ) + 1 / 4 * (R1.card : ℝ) + 3 / 8 * (R2.card : ℝ) ≤ k := by
    refine le_trans ?_ (biased_weight α T φ hφ fun u => hball _ (hφH u))
    have hpoint : ∀ j : Fin N, 3 / 4 * (if j ∈ S then (1 : ℝ) else 0) +
        1 / 4 * (if j ∈ R1 then (1 : ℝ) else 0) + 3 / 8 * (if j ∈ R2 then (1 : ℝ) else 0) ≤
        (1 - chi α (bit j) * (1 / 2 : ℝ) ^ hammingWeight (T j)) / 2 := by
      intro j
      by_cases hjS : j ∈ S
      · have h1 : j ∉ R1 := fun h => ((mR1 j).mp h).1 hjS
        have h2 : j ∉ R2 := fun h => ((mR2 j).mp h).1 hjS
        rw [if_pos hjS, if_neg h1, if_neg h2, chi_bit_one (hα j hjS), hTS j hjS, weight_bit]
        norm_num
      · rw [if_neg hjS]
        by_cases hw1 : hammingWeight (T j) = 1
        · have h1 : j ∈ R1 := (mR1 j).mpr ⟨hjS, hw1⟩
          have h2 : j ∉ R2 := fun h => ((mR2 j).mp h).2.2 hw1
          rw [if_pos h1, if_neg h2, hw1]
          rcases chi_cases α (bit j) with h | h <;> rw [h] <;> norm_num
        · have h1 : j ∉ R1 := fun h => hw1 ((mR1 j).mp h).2
          rw [if_neg h1]
          by_cases hT0 : T j = 0
          · have h2 : j ∉ R2 := fun h => ((mR2 j).mp h).2.1 hT0
            rw [if_neg h2, hT0, hammingWeight_zero]
            rcases chi_cases α (bit j) with h | h <;> rw [h] <;> norm_num
          · have h2 : j ∈ R2 := (mR2 j).mpr ⟨hjS, hT0, hw1⟩
            have hw2 : 2 ≤ hammingWeight (T j) := by
              have : hammingWeight (T j) ≠ 0 := fun h => hT0 (weight_eq_zero h)
              omega
            have hp : (1 / 2 : ℝ) ^ hammingWeight (T j) ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hw2
            have hp0 : (0 : ℝ) < (1 / 2 : ℝ) ^ hammingWeight (T j) := by positivity
            rw [if_pos h2]
            rcases chi_cases α (bit j) with h | h <;> rw [h] <;> linarith
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpoint j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_mem_ind, sum_mem_ind, sum_mem_ind] at hs
    exact hs
  -- zero-offset singleton rows
  let F : Finset (Fin N) := R1.filter fun j => α j = 0
  let I : Finset (Fin N) := S.filter fun i => ∃ j ∈ F, T j = bit i
  have hsing : ∀ j ∈ R1, ∃ i ∈ S, T j = bit i := by
    intro j hj
    have hw := ((mR1 j).mp hj).2
    rw [← card_supp, Finset.card_eq_one] at hw
    obtain ⟨i, hi⟩ := hw
    have hiT : T j i ≠ 0 := mem_supp.mp (by rw [hi]; exact Finset.mem_singleton_self i)
    refine ⟨i, hTsupp j i hiT, ?_⟩
    apply supp_injective
    rw [hi]
    ext l
    rw [Finset.mem_singleton, mem_supp]
    by_cases h : l = i
    · subst h; simp [bit_self]
    · simp [bit_ne h, h]
  have hF : n + F.card ≤ k + I.card := by
    have h1 := hball _ (hφH (ind I))
    rw [← card_supp] at h1
    have h2 : (S \ I) ∪ F ⊆ supp (α + φ (ind I)) := by
      intro j hj
      rw [mem_supp, Pi.add_apply, hφ]
      rcases Finset.mem_union.mp hj with h | h
      · obtain ⟨hjS, hjI⟩ := Finset.mem_sdiff.mp h
        rw [hα j hjS, hTS j hjS, dot_bit]
        simp [ind, hjI]
      · obtain ⟨hj1, hj0⟩ := Finset.mem_filter.mp h
        obtain ⟨i, hiS, hi⟩ := hsing j hj1
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨hiS, j, h, hi⟩
        rw [hj0, hi, dot_bit]
        simp [ind, hiI]
    have h3 : Disjoint (S \ I) F := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact ((mR1 j).mp (Finset.mem_filter.mp h2).1).1 (Finset.mem_sdiff.mp h1).1
    have h4 := le_trans (Finset.card_le_card h2) h1
    rw [Finset.card_union_of_disjoint h3] at h4
    have hIS0 : I ⊆ S := Finset.filter_subset _ _
    have h5 := Finset.card_sdiff_add_card_eq_card hIS0
    omega
  have hR1F : R1.card ≤ F.card + bs.card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro j hj
    by_cases h : α j = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
    · exact Finset.mem_union_right _ ((mbs j).mpr ⟨((mR1 j).mp hj).1, h⟩)
  -- choose the partner coordinates
  have hex : ∀ i ∈ I, ∃ j ∈ F, T j = bit i := fun i hi => (Finset.mem_filter.mp hi).2
  choose! jf hjF hjT using hex
  have hIS : I ⊆ S := Finset.filter_subset _ _
  have hjS : ∀ i ∈ I, jf i ∉ S := fun i hi =>
    ((mR1 _).mp (Finset.mem_filter.mp (hjF i hi)).1).1
  refine ⟨I, hIS, by omega, ?_, jf, hjS, hjT⟩
  -- rank step
  obtain ⟨Λ, hΛR, hΛi, hrank⟩ := rank_step H S T φ hφH hφ hrow hdim α hα hball R mR
  have hjinj : Set.InjOn jf (I : Set (Fin N)) := by
    intro i hi i' hi' h
    apply bit_injective
    rw [← hjT i hi, ← hjT i' hi', h]
  let J : Finset (Fin N) := I.image jf
  have hJcard : J.card = I.card := Finset.card_image_of_injOn hjinj
  have hJR : J ⊆ R := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have h1 := (mR1 _).mp (Finset.mem_filter.mp (hjF i hi)).1
    exact (mR _).mpr ⟨h1.1, hT1 _ h1.2⟩
  let B : Finset (Fin N) := (R \ J).filter fun j => (bit j : Cube N) ∈ Λ
  have hBRJ : B ⊆ R \ J := Finset.filter_subset _ _
  have hΛB : Λ.card ≤ B.card + I.card := by
    have h1 : Λ ⊆ (B ∪ J).image bit := by
      intro γ hγ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hΛR hγ)
      apply Finset.mem_image_of_mem
      by_cases h : j ∈ J
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hj, h⟩, hγ⟩)
    calc Λ.card ≤ ((B ∪ J).image bit).card := Finset.card_le_card h1
      _ ≤ (B ∪ J).card := Finset.card_image_le
      _ ≤ B.card + J.card := Finset.card_union_le _ _
      _ = _ := by rw [hJcard]
  set E := (R \ J) \ B with hE
  have hcRJ := Finset.card_sdiff_add_card_eq_card hJR
  have hcB := Finset.card_sdiff_add_card_eq_card hBRJ
  have hcSI := Finset.card_sdiff_add_card_eq_card hIS
  rw [← hE] at hcB
  -- top points
  set Top := (pts H).filter fun h => hammingWeight (α + h) = k with hTopdef
  have hPcard : ((S \ I).image (bit : Fin N → Cube N)).card = (S \ I).card :=
    Finset.card_image_of_injective _ bit_injective
  have hBcard : (B.image (bit : Fin N → Cube N)).card = B.card :=
    Finset.card_image_of_injective _ bit_injective
  have hPind : Indep H ((S \ I).image bit) := by
    intro g
    obtain ⟨h, hh, hag⟩ := hsurj (fun i => g (bit i))
    refine ⟨h, hh, ?_⟩
    intro γ hγ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hγ
    rw [dot_bit]; exact hag i (Finset.mem_sdiff.mp hi).1
  have hBind : Indep H (B.image bit) := by
    apply hΛi.subset
    intro γ hγ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hγ
    exact (Finset.mem_filter.mp hj).2
  have hv : ∀ h ∈ Top, (n : ℝ) - R.card - E.card ≤
      ∑ γ ∈ (S \ I).image bit, -chi α γ * chi h γ +
        ∑ γ ∈ B.image bit, -chi α γ * chi h γ := by
    intro h hh
    obtain ⟨hhH', hwk⟩ := Finset.mem_filter.mp hh
    have hhH := mem_pts.mp hhH'
    rw [Finset.sum_image fun _ _ _ _ h => bit_injective h,
      Finset.sum_image fun _ _ _ _ h => bit_injective h]
    let x : Fin N → ℝ := fun j => (1 - chi α (bit j) * chi h (bit j)) / 2
    have hxsum : ∑ j, x j = k := by rw [← weight_shift, hwk]
    have hx1 : ∀ j, x j ≤ 1 := by
      intro j
      simp only [x]
      rcases chi_cases α (bit j) with h1 | h1 <;> rcases chi_cases h (bit j) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    have e1 : ∑ j, x j = ∑ j ∈ Finset.univ \ S, x j + ∑ j ∈ S, x j :=
      (Finset.sum_sdiff (Finset.subset_univ S)).symm
    have hRsub : R ⊆ Finset.univ \ S := by
      intro j hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((mR j).mp hj).1⟩
    have e2 : ∑ j ∈ Finset.univ \ S, x j =
        ∑ j ∈ (Finset.univ \ S) \ R, x j + ∑ j ∈ R, x j := (Finset.sum_sdiff hRsub).symm
    have e3 : ∑ j ∈ S, x j = ∑ j ∈ S \ I, x j + ∑ j ∈ I, x j := (Finset.sum_sdiff hIS).symm
    have e4 : ∑ j ∈ R, x j = ∑ j ∈ R \ J, x j + ∑ j ∈ J, x j := (Finset.sum_sdiff hJR).symm
    have e5 : ∑ j ∈ R \ J, x j = ∑ j ∈ E, x j + ∑ j ∈ B, x j := (Finset.sum_sdiff hBRJ).symm
    have e6 : ∑ j ∈ I, x j + ∑ j ∈ J, x j = I.card := by
      rw [Finset.sum_image hjinj, ← Finset.sum_add_distrib]
      have h1 : ∀ i ∈ I, x i + x (jf i) = 1 := by
        intro i hi
        have h2 : chi h (bit (jf i)) = chi h (bit i) := by
          rw [chi_bit, chi_bit, hrow h hhH (jf i), hjT i hi, dot_bit]
        simp only [x]
        rw [chi_bit_one (hα i (hIS hi)), chi_bit_zero (Finset.mem_filter.mp (hjF i hi)).2, h2]
        ring
      rw [Finset.sum_congr rfl h1]; simp
    have e7 : ∑ j ∈ E, x j ≤ E.card := by
      calc ∑ j ∈ E, x j ≤ ∑ _j ∈ E, (1 : ℝ) := Finset.sum_le_sum fun j _ => hx1 j
        _ = _ := by simp
    have e8 : ∑ j ∈ (Finset.univ \ S) \ R, x j ≤ bs.card := by
      calc ∑ j ∈ (Finset.univ \ S) \ R, x j
          ≤ ∑ j ∈ (Finset.univ \ S) \ R, (if j ∈ bs then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro j hj
            obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hj
            have hjS' := (Finset.mem_sdiff.mp h1).2
            have hT0 : T j = 0 := by
              by_contra hne
              exact h2 ((mR j).mpr ⟨hjS', hne⟩)
            have hh0 : h j = 0 := by rw [hrow h hhH j, hT0, dotMod2_zero_right]
            by_cases hbj : j ∈ bs
            · rw [if_pos hbj]; exact hx1 j
            · have hα0 : α j = 0 := by
                by_contra hne
                exact hbj ((mbs j).mpr ⟨hjS', hne⟩)
              rw [if_neg hbj]
              simp only [x]
              rw [chi_bit_zero hα0, chi_bit_zero hh0]; norm_num
        _ ≤ ∑ j, (if j ∈ bs then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro j _ _
            split_ifs <;> norm_num
        _ = _ := sum_mem_ind bs
    have e9 : ∀ X : Finset (Fin N), ∑ j ∈ X, -chi α (bit j) * chi h (bit j) =
        2 * ∑ j ∈ X, x j - X.card := by
      intro X
      have h1 : ∀ j ∈ X, -chi α (bit j) * chi h (bit j) = 2 * x j - 1 := by
        intro j _; simp only [x]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
    rw [e9, e9]
    have r1 : ((R \ J).card : ℝ) + J.card = R.card := by exact_mod_cast hcRJ
    have r2 : (E.card : ℝ) + B.card = (R \ J).card := by exact_mod_cast hcB
    have r3 : ((S \ I).card : ℝ) + I.card = n := by exact_mod_cast hcSI
    have r4 : (n : ℝ) + bs.card ≤ k := by exact_mod_cast hb
    have r5 : (J.card : ℝ) = I.card := by exact_mod_cast hJcard
    linarith
  -- numerical conclusion
  have hD0 : (k : ℝ) - D ≤ n := by
    have h1 : (Top.card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      have h2 : Top.card ≤ 2 ^ n := by
        rw [← hdim, ← pts_card_eq_pow]
        exact Finset.card_filter_le _ _
      exact_mod_cast h2
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (le_trans htop h1)
  have hbR : (n : ℝ) + bs.card ≤ k := by exact_mod_cast hb
  have hbs0 : (0 : ℝ) ≤ bs.card := Nat.cast_nonneg _
  have hFR : (n : ℝ) + F.card ≤ k + I.card := by exact_mod_cast hF
  have hR1R : (R1.card : ℝ) ≤ F.card + bs.card := by exact_mod_cast hR1F
  have hR12R : (R.card : ℝ) = R1.card + R2.card := by exact_mod_cast hR12
  have hrankR : (R.card : ℝ) + 2 * n ≤ Λ.card + 2 * k := by exact_mod_cast hrank
  have hΛBR : (Λ.card : ℝ) ≤ B.card + I.card := by exact_mod_cast hΛB
  have hEB : (E.card : ℝ) + B.card + I.card = R.card := by
    have : E.card + B.card + I.card = R.card := by omega
    exact_mod_cast this
  have hIlow : 3 * (R.card : ℝ) - 2 * n - 10 * (k - n) ≤ I.card := by linarith
  by_cases hrn : R.card ≤ n
  · have hq : (B.image (bit : Fin N → Cube N)).card ≤ ((S \ I).image (bit : Fin N → Cube N)).card := by
      rw [hBcard, hPcard]; omega
    have hch := chernoff H (fun γ => -chi α γ)
      (fun γ => by rcases chi_cases α γ with h | h <;> rw [h] <;> norm_num)
      _ _ hPind hBind hq Top (Finset.filter_subset _ _) _ hv
    rw [hPcard, pts_card_eq_pow, hdim] at hch
    have hSIr : ((S \ I).card : ℝ) = n - I.card := by
      have : ((S \ I).card : ℝ) + I.card = n := by exact_mod_cast hcSI
      linarith
    rw [hSIr] at hch
    have hlog : Real.log 2 * ((k : ℝ) - D) + ((n : ℝ) - R.card - E.card) / 12 ≤
        Real.log 2 * n + ((n : ℝ) - I.card) / 72 := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos (by norm_num),
        ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]
      refine le_trans (mul_le_mul_of_nonneg_right htop (Real.exp_pos _).le) ?_
      push_cast at hch
      exact hch
    have hl2 : Real.log 2 ≤ 7 / 10 := by
      have := Real.log_two_lt_d9; linarith
    have hl0 : 0 ≤ (D - ((k : ℝ) - n)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hl2 hl0
    have hd0 : 0 ≤ (k : ℝ) - n := by linarith
    nlinarith
  · push_neg at hrn
    have : (n : ℝ) < R.card := by exact_mod_cast hrn
    nlinarith

theorem rigidity_frame {k : ℕ} {a : Cube N} {H : Submodule (ZMod 2) (Cube N)} {D : ℝ}
    (hD : 1 ≤ D) (hball : ∀ h ∈ H, hammingWeight (a + h) ≤ k)
    (htop : (2 : ℝ) ^ ((k : ℝ) - D) ≤
      (((pts H).filter fun h => hammingWeight (a + h) = k).card : ℝ)) :
    ∃ (S : Finset (Fin N)) (T : Fin N → Cube N) (φ : Cube N →ₗ[ZMod 2] Cube N),
      (∀ u, φ u ∈ H) ∧ (∀ u j, φ u j = dotMod2 u (T j)) ∧ (∀ i ∈ S, T i = bit i) ∧
      Module.finrank (ZMod 2) H = S.card ∧ S.card ≤ k ∧
      ∃ I : Finset (Fin N), I ⊆ S ∧ (k : ℝ) - 1300 * D ≤ (I.card : ℝ) ∧
        ∃ jf : Fin N → Fin N, (∀ i ∈ I, jf i ∉ S) ∧ (∀ i ∈ I, T (jf i) = bit i) := by
  obtain ⟨S, T, φ, hφH, hφ, hrow, hTS, hTsupp, hsurj, hdim⟩ := exists_frame H
  obtain ⟨h1, hh1, hag⟩ := hsurj (fun i => 1 + a i)
  have hα : ∀ i ∈ S, (a + h1) i = 1 := by
    intro i hi
    rw [Pi.add_apply, hag i hi]
    have : ∀ b : ZMod 2, b + (1 + b) = 1 := by decide
    exact this _
  have hball' : ∀ h ∈ H, hammingWeight (a + h1 + h) ≤ k := by
    intro h hh
    rw [add_assoc]; exact hball _ (H.add_mem hh1 hh)
  have htop' : (2 : ℝ) ^ ((k : ℝ) - D) ≤
      (((pts H).filter fun h => hammingWeight (a + h1 + h) = k).card : ℝ) := by
    refine le_trans htop ?_
    have hle : ((pts H).filter fun h => hammingWeight (a + h) = k).card ≤
        ((pts H).filter fun h => hammingWeight (a + h1 + h) = k).card := by
      apply Finset.card_le_card_of_injOn (fun h => h + h1)
      · intro h hh
        obtain ⟨hh', hw⟩ := Finset.mem_filter.mp hh
        apply Finset.mem_coe.mpr
        refine Finset.mem_filter.mpr ⟨mem_pts.mpr (H.add_mem (mem_pts.mp hh') hh1), ?_⟩
        have he : a + h1 + (h + h1) = a + h := by
          have := cube_add_self h1
          calc a + h1 + (h + h1) = a + h + (h1 + h1) := by abel
            _ = a + h := by rw [this, add_zero]
        rw [he]; exact hw
      · intro x _ y _ h
        exact add_right_cancel h
    exact_mod_cast hle
  obtain ⟨I, hIS, hSk, hIk, jf, hj1, hj2⟩ :=
    rigidity_norm H S T φ hφH hφ hrow hTS hTsupp hsurj hdim (a + h1) hα hball' hD htop'
  exact ⟨S, T, φ, hφH, hφ, hTS, hdim, hSk, I, hIS, hIk, jf, hj1, hj2⟩

theorem rigidity {k : ℕ} {a : Cube N} {H : Submodule (ZMod 2) (Cube N)} {D : ℝ}
    (hD : 1 ≤ D) (hball : ∀ h ∈ H, hammingWeight (a + h) ≤ k)
    (htop : (2 : ℝ) ^ ((k : ℝ) - D) ≤
      (((pts H).filter fun h => hammingWeight (a + h) = k).card : ℝ)) :
    ∃ M : ℕ, (k : ℝ) - 1300 * D ≤ (M : ℝ) ∧ M ≤ k ∧
      ∃ L : Cube M →ₗ[ZMod 2] Cube N, (∀ x, L x ∈ H) ∧
        (∀ x, 2 * hammingWeight x ≤ hammingWeight (L x)) := by
  obtain ⟨S, T, φ, hφH, hφ, hTS, _, hSk, I, hIS, hIk, jf, hj1, hj2⟩ :=
    rigidity_frame hD hball htop
  exact ⟨I.card, hIk, le_trans (Finset.card_le_card hIS) hSk,
    dup_map H S I hIS T φ hφH hφ hTS jf hj1 hj2⟩

/-- The full conclusion of Lemma 4: a linear parameterization of `H` by `n` bits, with explicit
disjoint pairs of output coordinates equal to the parameter bits in `I`. -/
theorem rigidity_full {k : ℕ} {a : Cube N} {H : Submodule (ZMod 2) (Cube N)} {D : ℝ}
    (hD : 1 ≤ D) (hball : ∀ h ∈ H, hammingWeight (a + h) ≤ k)
    (htop : (2 : ℝ) ^ ((k : ℝ) - D) ≤
      (((pts H).filter fun h => hammingWeight (a + h) = k).card : ℝ)) :
    ∃ (n : ℕ) (L : Cube n →ₗ[ZMod 2] Cube N) (I : Finset (Fin n)) (p q : Fin n → Fin N),
      (k : ℝ) - D ≤ (n : ℝ) ∧ n ≤ k ∧ Function.Injective L ∧ LinearMap.range L = H ∧
      (k : ℝ) - 1300 * D ≤ (I.card : ℝ) ∧
      (∀ i ∈ I, p i ≠ q i ∧ ∀ x, L x (p i) = x i ∧ L x (q i) = x i) ∧
      (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
        Disjoint ({p i, q i} : Finset (Fin N)) {p i', q i'}) := by
  obtain ⟨S, T, φ, hφH, hφ, hTS, hdim, hSk, I, hIS, hIk, jf, hj1, hj2⟩ :=
    rigidity_frame hD hball htop
  let ψ : Cube S.card →ₗ[ZMod 2] Cube N :=
    { toFun := fun x i => if h : i ∈ S then x (S.equivFin ⟨i, h⟩) else 0
      map_add' := by
        intro x y; funext i
        by_cases h : i ∈ S <;> simp [h]
      map_smul' := by
        intro c x; funext i
        by_cases h : i ∈ S <;> simp [h] }
  let e : Fin S.card → Fin N := fun m => (S.equivFin.symm m).1
  have heS : ∀ m, e m ∈ S := fun m => (S.equivFin.symm m).2
  have he : Function.Injective e := by
    intro m m' h
    exact S.equivFin.symm.injective (Subtype.ext h)
  have hψ : ∀ x m, ψ x (e m) = x m := by
    intro x m
    change (if h : e m ∈ S then x (S.equivFin ⟨e m, h⟩) else 0) = x m
    rw [dif_pos (heS m)]
    congr 1
    exact S.equivFin.apply_symm_apply m
  have h1 : ∀ x m, φ (ψ x) (e m) = x m := by
    intro x m
    rw [hφ, hTS _ (heS m), dot_bit, hψ]
  have h2 : ∀ x m, e m ∈ I → φ (ψ x) (jf (e m)) = x m := by
    intro x m hm
    rw [hφ, hj2 _ hm, dot_bit, hψ]
  have hinj : Function.Injective (φ.comp ψ) := by
    intro x y hxy
    funext m
    exact (h1 x m).symm.trans ((congrFun hxy (e m)).trans (h1 y m))
  have hrange : LinearMap.range (φ.comp ψ) = H := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      exact hφH _
    · rw [LinearMap.finrank_range_of_inj hinj, hdim, Module.finrank_fin_fun]
  have hn : (k : ℝ) - D ≤ (S.card : ℝ) := by
    have h3 : (((pts H).filter fun h => hammingWeight (a + h) = k).card : ℝ) ≤
        (2 : ℝ) ^ (S.card : ℝ) := by
      rw [Real.rpow_natCast]
      have h4 : ((pts H).filter fun h => hammingWeight (a + h) = k).card ≤ 2 ^ S.card := by
        rw [← hdim, ← pts_card_eq_pow]
        exact Finset.card_filter_le _ _
      exact_mod_cast h4
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (le_trans htop h3)
  have hcard : I.card ≤ (Finset.univ.filter fun m => e m ∈ I).card := by
    refine le_trans (Finset.card_le_card ?_)
      (Finset.card_image_le (s := Finset.univ.filter fun m => e m ∈ I) (f := e))
    intro i hi
    have h3 : e (S.equivFin ⟨i, hIS hi⟩) = i := by
      change (S.equivFin.symm (S.equivFin ⟨i, hIS hi⟩)).1 = i
      rw [Equiv.symm_apply_apply]
    refine Finset.mem_image.mpr ⟨S.equivFin ⟨i, hIS hi⟩, ?_, h3⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h3]; exact hi⟩
  refine ⟨S.card, φ.comp ψ, Finset.univ.filter fun m => e m ∈ I, e, fun m => jf (e m),
    hn, hSk, hinj, hrange, le_trans hIk (by exact_mod_cast hcard), ?_, ?_⟩
  · intro m hm
    have hmI := (Finset.mem_filter.mp hm).2
    refine ⟨fun h => hj1 _ hmI ?_, fun x => ⟨h1 x m, h2 x m hmI⟩⟩
    have h' : e m = jf (e m) := h
    rw [← h']; exact heS m
  · intro m hm m' hm' hne
    have hmI := (Finset.mem_filter.mp hm).2
    have hmI' := (Finset.mem_filter.mp hm').2
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with hx | hx <;> rcases hx' with hx' | hx'
    · exact hne (he (hx.symm.trans hx'))
    · exact hj1 _ hmI' (by rw [← hx', hx]; exact heS m)
    · exact hj1 _ hmI (by rw [← hx, hx']; exact heS m')
    · apply hne
      apply he
      apply bit_injective
      rw [← hj2 _ hmI, ← hj2 _ hmI', ← hx, ← hx']

end BinaryDPGap.TopLayer
