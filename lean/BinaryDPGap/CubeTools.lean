module

public import BinaryDPGap.Definitions

@[expose] public section

/-!
# Elementary tools on the binary cube

Supporting lemmas (all proved) used by the Fourier reduction and the later sections:
signs, product form of characters, sums over subcubes, parity of Hamming weight,
information sets of linear subspaces, and the explicit function of Section 2.
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.CubeTools

/-! ## Signs -/

/-- Real sign `(-1)^a` of a bit `a`. -/
noncomputable def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by simp [sgn]

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn_zero, sgn_one, h11]

lemma sgn_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    sgn (∑ i ∈ s, g i) = ∏ i ∈ s, sgn (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

lemma sgn_cases (a : ZMod 2) : sgn a = 1 ∨ sgn a = -1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact Or.inl sgn_zero
  · exact Or.inr sgn_one

lemma chi_eq_sgn {N : ℕ} (x y : Cube N) : chi x y = sgn (dotMod2 x y) := by
  unfold chi sgn; rfl

lemma chi_eq_prod {N : ℕ} (x y : Cube N) : chi x y = ∏ i, sgn (x i * y i) := by
  rw [chi_eq_sgn, dotMod2, sgn_sum]

lemma chi_cases {N : ℕ} (x y : Cube N) : chi x y = 1 ∨ chi x y = -1 := by
  rw [chi_eq_sgn]; exact sgn_cases _

lemma sum_zmod2 (g : ZMod 2 → ℝ) : ∑ a : ZMod 2, g a = g 0 + g 1 :=
  Fin.sum_univ_two g

lemma cube_add_self {N : ℕ} (x : Cube N) : x + x = 0 := by
  ext i
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h (x i)

lemma cube_sub_eq_add {N : ℕ} (x y : Cube N) : x - y = x + y := by
  ext i
  have h : ∀ a b : ZMod 2, a - b = a + b := by decide
  exact h (x i) (y i)

/-! ## Supports -/

/-- Support of a binary vector. -/
def supp {N : ℕ} (y : Cube N) : Edge N := Finset.univ.filter fun i => y i ≠ 0

lemma mem_supp {N : ℕ} {y : Cube N} {i : Fin N} : i ∈ supp y ↔ y i ≠ 0 := by
  simp [supp]

lemma card_supp {N : ℕ} (y : Cube N) : (supp y).card = hammingWeight y := rfl

/-- Indicator vector of a finite set of coordinates. -/
def ind {N : ℕ} (E : Edge N) : Cube N := fun i => if i ∈ E then 1 else 0

lemma supp_ind {N : ℕ} (E : Edge N) : supp (ind E) = E := by
  ext i
  by_cases h : i ∈ E <;> simp [mem_supp, ind, h]

lemma ind_supp {N : ℕ} (y : Cube N) : ind (supp y) = y := by
  ext i
  rcases zmod2_cases (y i) with h | h <;> simp [ind, mem_supp, h]

lemma supp_injective {N : ℕ} : Function.Injective (supp : Cube N → Edge N) := by
  intro x y h
  rw [← ind_supp x, ← ind_supp y, h]

lemma hammingWeight_ind {N : ℕ} (E : Edge N) : hammingWeight (ind E) = E.card := by
  rw [← card_supp, supp_ind]

lemma hammingWeight_zero {N : ℕ} : hammingWeight (0 : Cube N) = 0 := by
  simp [hammingWeight]

/-- The unit vector at coordinate `i`. -/
def bit {N : ℕ} (i : Fin N) : Cube N := fun j => if j = i then 1 else 0

lemma bit_self {N : ℕ} (i : Fin N) : bit i i = 1 := by simp [bit]

lemma bit_ne {N : ℕ} {i j : Fin N} (h : j ≠ i) : bit i j = 0 := by simp [bit, h]

lemma chi_bit {N : ℕ} (w : Cube N) (i : Fin N) : chi w (bit i) = sgn (w i) := by
  rw [chi_eq_sgn]
  congr 1
  simp [dotMod2, bit]

/-- The support of `y` is contained in `E`. -/
def SubE {N : ℕ} (E : Edge N) (y : Cube N) : Prop := ∀ i, y i ≠ 0 → i ∈ E

lemma subE_iff {N : ℕ} {E : Edge N} {y : Cube N} : SubE E y ↔ supp y ⊆ E := by
  constructor
  · intro h i hi; exact h i (mem_supp.mp hi)
  · intro h i hi; exact h (mem_supp.mpr hi)

/-! ## Parity of the Hamming weight -/

lemma sum_eq_weight {N : ℕ} (y : Cube N) : ∑ i, y i = (hammingWeight y : ZMod 2) := by
  unfold hammingWeight
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases zmod2_cases (y i) with h | h <;> simp [h]

lemma natCast_zmod2_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

lemma chi_ones {N : ℕ} (y : Cube N) :
    chi (fun _ => 1) y = if Even (hammingWeight y) then 1 else -1 := by
  have h : dotMod2 (fun _ => 1) y = (hammingWeight y : ZMod 2) := by
    rw [← sum_eq_weight]; simp [dotMod2]
  unfold chi
  rw [h]
  simp only [natCast_zmod2_eq_zero_iff]

/-! ## Character sums over a subcube -/

lemma sum_subcube {N : ℕ} (E : Edge N) (w : Cube N) :
    ∑ y : Cube N, (if SubE E y then chi w y else 0) =
      if ∀ i ∈ E, w i = 0 then (2 : ℝ) ^ E.card else 0 := by
  have h1 : ∀ y : Cube N, (if SubE E y then chi w y else 0) =
      ∏ i, (if i ∈ E then sgn (w i * y i) else if y i = 0 then (1 : ℝ) else 0) := by
    intro y
    by_cases h : SubE E y
    · rw [if_pos h, chi_eq_prod]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ E
      · simp [hi]
      · have h0 : y i = 0 := by
          by_contra hne
          exact hi (h i hne)
        simp [hi, h0, sgn_zero]
    · rw [if_neg h]
      unfold SubE at h
      push_neg at h
      obtain ⟨i, hi1, hi2⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi1, hi2]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (ZMod 2)))
    (fun i a => if i ∈ E then sgn (w i * a) else if a = 0 then (1 : ℝ) else 0)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ i, ∑ a : ZMod 2,
      (if i ∈ E then sgn (w i * a) else if a = 0 then (1 : ℝ) else 0) =
      if i ∈ E then (if w i = 0 then 2 else 0) else 1 := by
    intro i
    rw [sum_zmod2]
    by_cases hi : i ∈ E
    · rcases zmod2_cases (w i) with h | h
      · simp [hi, h, sgn_zero]; norm_num
      · simp [hi, h, sgn_zero, sgn_one]
    · simp [hi]
  simp_rw [h3]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  by_cases hall : ∀ i ∈ E, w i = 0
  · rw [if_pos hall, Finset.prod_congr rfl (fun i hi => if_pos (hall i hi)), Finset.prod_const]
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨i, hi, hwi⟩ := hall
    exact Finset.prod_eq_zero hi (if_neg hwi)

/-! ## Information sets of a linear subspace -/

/-- Every subspace `H` has a set `S` of coordinates on which projection is bijective. -/
lemma info_set {N : ℕ} (H : Submodule (ZMod 2) (Cube N)) :
    ∃ S : Finset (Fin N), (∀ g : Cube N, ∃ h ∈ H, ∀ i ∈ S, h i = g i) ∧
      (∀ h ∈ H, (∀ i ∈ S, h i = 0) → h = 0) := by
  let Q : Finset (Fin N) → Prop := fun S => ∀ g : Cube N, ∃ h ∈ H, ∀ i ∈ S, h i = g i
  have hne : (Finset.univ.filter Q).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro g
    exact ⟨0, H.zero_mem, by simp⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Q) Finset.card hne
  have hQ : Q S := (Finset.mem_filter.mp hS).2
  refine ⟨S, hQ, ?_⟩
  intro h hh hz
  by_contra hne0
  have hex : ∃ j, h j ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne0 (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hjS : j ∉ S := fun hjS => hj (hz j hjS)
  have hj1 : h j = 1 := (zmod2_cases _).resolve_left hj
  have hQ' : Q (insert j S) := by
    intro g
    obtain ⟨h', hh', hag⟩ := hQ g
    refine ⟨h' + (g j - h' j) • h, H.add_mem hh' (H.smul_mem _ hh), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [hj1]
    · simp [hag i hi, hz i hi]
  have hle := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ'⟩)
  rw [Finset.card_insert_of_notMem hjS] at hle
  omega

/-- A subspace is determined by an information set, so `|H| = 2^|S|`. -/
lemma card_eq_of_info_set {N : ℕ} (H : Submodule (ZMod 2) (Cube N)) (S : Finset (Fin N))
    (hsurj : ∀ g : Cube N, ∃ h ∈ H, ∀ i ∈ S, h i = g i)
    (hinj : ∀ h ∈ H, (∀ i ∈ S, h i = 0) → h = 0) :
    Fintype.card H = 2 ^ S.card := by
  have hb : Function.Bijective (fun h : H => fun i : S => h.1 i.1) := by
    constructor
    · intro a b hab
      have h0 : a.1 - b.1 = 0 := by
        apply hinj _ (H.sub_mem a.2 b.2)
        intro i hi
        have := congr_fun hab ⟨i, hi⟩
        simp only at this
        simp [this]
      exact Subtype.ext (sub_eq_zero.mp h0)
    · intro g
      obtain ⟨h, hh, hag⟩ := hsurj (fun i => if hi : i ∈ S then g ⟨i, hi⟩ else 0)
      refine ⟨⟨h, hh⟩, ?_⟩
      funext i
      have := hag i.1 i.2
      simpa using this
  rw [Fintype.card_of_bijective hb]
  simp [ZMod.card]

/-! ## The explicit function of Section 2 -/

/-- Contribution of the edge `E` with sign vector `w` at frequency `y`, restricted by `P`. -/
noncomputable def edgeTerm {N : ℕ} (P : Cube N → Prop) (E : Edge N) (w y : Cube N) : ℝ :=
  if SubE E y ∧ P y then chi w y else 0

lemma edgeTerm_pos {N : ℕ} {P : Cube N → Prop} {E : Edge N} {w y : Cube N}
    (h : SubE E y) (hP : P y) : edgeTerm P E w y = chi w y := if_pos ⟨h, hP⟩

lemma edgeTerm_neg {N : ℕ} {P : Cube N → Prop} {E : Edge N} {w y : Cube N}
    (h : ¬ (SubE E y ∧ P y)) : edgeTerm P E w y = 0 := if_neg h

/-- `f(y) = ∑_{E ∈ H, supp y ⊆ E, P y} (-1)^{v_E · y} - c · [y = 0]`. -/
noncomputable def dpF {N : ℕ} (H : Finset (Edge N)) (v : Edge N → Cube N)
    (P : Cube N → Prop) (c : ℝ) (y : Cube N) : ℝ :=
  (∑ E ∈ H, edgeTerm P E (v E) y) - if y = 0 then c else 0

variable {N k m c : ℕ} {H : Finset (Edge N)} {v : Edge N → Cube N} {P : Cube N → Prop}

lemma dpF_isInt : IsIntValued (dpF H v P (c : ℝ)) := by
  intro y
  refine ⟨(∑ E ∈ H, if SubE E y ∧ P y then (if dotMod2 (v E) y = 0 then 1 else -1) else 0) -
    if y = 0 then (c : ℤ) else 0, ?_⟩
  unfold dpF edgeTerm chi
  push_cast
  rfl

lemma dpF_zero (hcard : H.card = m) (hP0 : P 0) :
    dpF H v P (c : ℝ) 0 = (m : ℝ) - (c : ℝ) := by
  have h : ∀ E ∈ H, edgeTerm P E (v E) 0 = (1 : ℝ) := by
    intro E _
    have hs : SubE E (0 : Cube N) := fun i hi => absurd rfl hi
    rw [edgeTerm_pos hs hP0, chi_zero_right]
  unfold dpF
  rw [Finset.sum_congr rfl h]
  simp [hcard]

lemma dpF_supported (hunif : IsUniform k H) : SupportedOnBall k (dpF H v P (c : ℝ)) := by
  intro y hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [hammingWeight_zero] at hy
    omega
  unfold dpF
  rw [if_neg hy0, sub_zero]
  apply Finset.sum_eq_zero
  intro E hE
  apply edgeTerm_neg
  rintro ⟨hs, _⟩
  have := Finset.card_le_card (subE_iff.mp hs)
  rw [card_supp, hunif E hE] at this
  omega

lemma dpF_ne_zero_imp (hP0 : P 0) {y : Cube N} (h : dpF H v P (c : ℝ) y ≠ 0) : P y := by
  by_contra hP
  apply h
  have hy0 : y ≠ 0 := by rintro rfl; exact hP hP0
  unfold dpF
  rw [if_neg hy0, sub_zero]
  apply Finset.sum_eq_zero
  intro E _
  exact edgeTerm_neg fun hh => hP hh.2

lemma dpF_top (hk : 0 < k) (hunif : IsUniform k H) {y : Cube N} (hy : hammingWeight y = k)
    (hPy : P y) :
    dpF H v P (c : ℝ) y = if supp y ∈ H then chi (v (supp y)) y else 0 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [hammingWeight_zero] at hy
    omega
  unfold dpF
  rw [if_neg hy0, sub_zero]
  have h : ∀ E ∈ H, edgeTerm P E (v E) y =
      if supp y = E then chi (v E) y else (0 : ℝ) := by
    intro E hE
    have hiff : (SubE E y ∧ P y) ↔ supp y = E := by
      constructor
      · rintro ⟨hs, _⟩
        apply Finset.eq_of_subset_of_card_le (subE_iff.mp hs)
        rw [card_supp, hunif E hE, hy]
      · intro he
        exact ⟨subE_iff.mpr (he ▸ Finset.Subset.refl _), hPy⟩
    unfold edgeTerm
    simp only [hiff]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]

lemma dpF_topSupport_iff (hk : 0 < k) (hunif : IsUniform k H)
    (hPk : ∀ y : Cube N, hammingWeight y = k → P y) {y : Cube N} :
    y ∈ topSupport k (dpF H v P (c : ℝ)) ↔ supp y ∈ H := by
  constructor
  · intro h
    simp only [topSupport, topLayer, Finset.mem_filter, Finset.mem_univ, true_and] at h
    by_contra hn
    apply h.2
    rw [dpF_top hk hunif h.1 (hPk y h.1), if_neg hn]
  · intro h
    have hw : hammingWeight y = k := by rw [← card_supp]; exact hunif _ h
    simp only [topSupport, topLayer, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hw, ?_⟩
    rw [dpF_top hk hunif hw (hPk y hw), if_pos h]
    rcases chi_cases (v (supp y)) y with h1 | h1 <;> rw [h1] <;> norm_num

lemma dpF_topSupport_card (hk : 0 < k) (hcard : H.card = m) (hunif : IsUniform k H)
    (hPk : ∀ y : Cube N, hammingWeight y = k → P y) :
    (topSupport k (dpF H v P (c : ℝ))).card = m := by
  rw [← hcard]
  apply Finset.card_bij (fun y _ => supp y)
  · intro y hy
    exact (dpF_topSupport_iff hk hunif hPk).mp hy
  · intro y _ z _ h
    exact supp_injective h
  · intro E hE
    refine ⟨ind E, ?_, supp_ind E⟩
    rw [dpF_topSupport_iff hk hunif hPk, supp_ind]
    exact hE

lemma dpF_posDef
    (hpos : ∀ x : Cube N, (c : ℝ) ≤
      ∑ E ∈ H, ∑ y : Cube N, edgeTerm P E (v E) y * chi y x) :
    IsPosDef (dpF H v P (c : ℝ)) := by
  intro x
  unfold fourier
  apply mul_nonneg (by positivity)
  have h : ∑ y, dpF H v P (c : ℝ) y * chi y x =
      (∑ E ∈ H, ∑ y : Cube N, edgeTerm P E (v E) y * chi y x) - c := by
    unfold dpF
    simp_rw [sub_mul, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    rw [Finset.sum_eq_single (0 : Cube N)]
    · simp [chi_zero_left]
    · intro b _ hb
      simp [hb]
    · simp
  rw [h]
  linarith [hpos x]

/-- Bit vector of a Boolean word. -/
def b2v {N : ℕ} (u : Fin N → Bool) : Cube N := fun i => if u i then 1 else 0

/-- Boolean word of a bit vector. -/
def v2b {N : ℕ} (x : Cube N) : Fin N → Bool := fun i => decide (x i ≠ 0)

lemma b2v_add_eq_zero {u : Fin N → Bool} {x : Cube N} {i : Fin N} (h : v2b x i = u i) :
    (b2v u + x) i = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (x i) with hx | hx <;> simp [v2b, hx] at h <;>
    simp [b2v, hx, ← h, h11]

lemma b2v_add_add_one_eq_zero {u : Fin N → Bool} {x : Cube N} {i : Fin N}
    (h : v2b x i ≠ u i) : (b2v u + x + (fun _ => 1 : Cube N)) i = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (x i) with hx | hx <;> simp [v2b, hx] at h <;>
    simp [b2v, hx, h, h11]

/-- Contribution of one clause to the Fourier side. -/
lemma sum_unary_edge (E : Edge N) (w x : Cube N) :
    ∑ y : Cube N, edgeTerm (fun _ => True) E w y * chi y x =
      if ∀ i ∈ E, (w + x) i = 0 then (2 : ℝ) ^ E.card else 0 := by
  rw [← sum_subcube]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : SubE E y
  · rw [edgeTerm_pos h trivial, if_pos h, chi_add_left, chi_comm y x]
  · rw [edgeTerm_neg (fun hh => h hh.1), if_neg h, zero_mul]

/-- Contribution of one antipodal pair to the Fourier side. -/
lemma sum_antipodal_edge (E : Edge N) (w x : Cube N) :
    ∑ y : Cube N, edgeTerm (fun y => Even (hammingWeight y)) E w y * chi y x =
      ((if ∀ i ∈ E, (w + x) i = 0 then (2 : ℝ) ^ E.card else 0) +
        (if ∀ i ∈ E, (w + x + (fun _ => 1 : Cube N)) i = 0 then (2 : ℝ) ^ E.card else 0)) / 2 := by
  rw [← sum_subcube, ← sum_subcube, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : SubE E y
  · by_cases he : Even (hammingWeight y)
    · rw [edgeTerm_pos h he, if_pos h, if_pos h, chi_add_left (w + x), chi_ones, if_pos he,
        chi_add_left, chi_comm y x]
      ring
    · rw [edgeTerm_neg (fun hh => he hh.2), if_pos h, if_pos h, chi_add_left (w + x), chi_ones,
        if_neg he]
      ring
  · rw [edgeTerm_neg (fun hh => h hh.1), if_neg h, if_neg h]
    ring

end BinaryDPGap.CubeTools
