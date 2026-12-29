module

public import BinaryDPGap.IdempotentDecomp

@[expose] public section

/-!
# Proposition 3.1 and Lemmas 4 and 5 exactly as stated in the paper

The versions in `RigidityAndPositivity` and `IdempotentDecomp` are shaped for the final argument:
`GroupedDecomp.L i` is an upper bound for the number of supporting cosets, and
`HasDuplicatePairs` keeps only the weight inequality that Lemma 5 needs. Here the same results
are given with the paper's own conclusions.
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.PaperForms

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools BinaryDPGap.RigidityAndPositivity

/-- For every parameter bit in `I` there are two distinct output coordinates of `L` equal to that
bit, and the pairs are pairwise disjoint. -/
def DuplicatePairs {N n : ℕ} (L : Cube n →ₗ[ZMod 2] Cube N) (I : Finset (Fin n)) : Prop :=
  ∃ p q : Fin n → Fin N,
    (∀ i ∈ I, p i ≠ q i ∧ ∀ x, L x (p i) = x i ∧ L x (q i) = x i) ∧
    (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint ({p i, q i} : Finset (Fin N)) {p i', q i'})

/-- **Lemma 4**, as stated in the paper. -/
theorem lemma4 {N k : ℕ} {A : AffineSubspaceF2 N} {D : ℝ} (hD : 1 ≤ D)
    (hball : ∀ x : Cube N, memAffine A x → hammingWeight x ≤ k)
    (htop : (2 : ℝ) ^ ((k : ℝ) - D) ≤ ((affineFinset A ∩ topLayer N k).card : ℝ)) :
    ∃ (n : ℕ) (L : Cube n →ₗ[ZMod 2] Cube N) (I : Finset (Fin n)),
      (k : ℝ) - D ≤ (n : ℝ) ∧ n ≤ k ∧ Function.Injective L ∧ LinearMap.range L = A.2 ∧
      (k : ℝ) - 1300 * D ≤ (I.card : ℝ) ∧ DuplicatePairs L I := by
  have hball' : ∀ h ∈ A.2, hammingWeight (A.1 + h) ≤ k := by
    intro h hh
    apply hball
    unfold memAffine
    rwa [add_sub_cancel_left]
  have htop' : (2 : ℝ) ^ ((k : ℝ) - D) ≤
      (((pts A.2).filter fun h => hammingWeight (A.1 + h) = k).card : ℝ) := by
    refine le_trans htop ?_
    have hle : (affineFinset A ∩ topLayer N k).card ≤
        ((pts A.2).filter fun h => hammingWeight (A.1 + h) = k).card := by
      apply Finset.card_le_card_of_injOn (fun x => x - A.1)
      · intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hx)
        have h3 : x - A.1 ∈ A.2 := (Finset.mem_filter.mp h1).2
        apply Finset.mem_coe.mpr
        refine Finset.mem_filter.mpr ⟨mem_pts.mpr h3, ?_⟩
        rw [add_sub_cancel]
        exact (Finset.mem_filter.mp h2).2
      · intro x _ y _ h
        exact sub_left_injective h
    exact_mod_cast hle
  obtain ⟨n, L, I, p, q, h1, h2, h3, h4, h5, h6, h7⟩ :=
    TopLayer.rigidity_full (a := A.1) (H := A.2) hD hball' htop'
  exact ⟨n, L, I, h1, h2, h3, h4, h5, p, q, h6, h7⟩

/-- Disjoint duplicate pairs give the weight inequality used in the proof of Lemma 5. -/
lemma hasDuplicatePairs {N n : ℕ} {H : Submodule (ZMod 2) (Cube N)}
    (L : Cube n →ₗ[ZMod 2] Cube N) (hL : ∀ x, L x ∈ H) (I : Finset (Fin n))
    (hd : DuplicatePairs L I) : HasDuplicatePairs H I.card := by
  obtain ⟨p, q, hpq, hdisj⟩ := hd
  let ψ : Cube I.card →ₗ[ZMod 2] Cube n :=
    { toFun := fun x i => if h : i ∈ I then x (I.equivFin ⟨i, h⟩) else 0
      map_add' := by
        intro x y; funext i
        by_cases h : i ∈ I <;> simp [h]
      map_smul' := by
        intro c x; funext i
        by_cases h : i ∈ I <;> simp [h] }
  let e : Fin I.card → Fin n := fun m => (I.equivFin.symm m).1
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
  have hsep : ∀ m m', m ≠ m' → ∀ c, c ∈ ({p (e m), q (e m)} : Finset (Fin N)) →
      c ∉ ({p (e m'), q (e m')} : Finset (Fin N)) := by
    intro m m' hne c hc
    exact Finset.disjoint_left.mp
      (hdisj _ (heI m) _ (heI m') fun h => hne (he h)) hc
  have hpinj : Function.Injective fun m => p (e m) := by
    intro m m' h
    by_contra hne
    exact hsep m m' hne (p (e m)) (by simp) (by rw [show p (e m) = p (e m') from h]; simp)
  have hqinj : Function.Injective fun m => q (e m) := by
    intro m m' h
    by_contra hne
    exact hsep m m' hne (q (e m)) (by simp) (by rw [show q (e m) = q (e m') from h]; simp)
  refine ⟨L.comp ψ, fun x => hL _, ?_⟩
  intro x
  have h1 : ∀ m, L (ψ x) (p (e m)) = x m := fun m => by
    rw [((hpq _ (heI m)).2 (ψ x)).1, hψ]
  have h2 : ∀ m, L (ψ x) (q (e m)) = x m := fun m => by
    rw [((hpq _ (heI m)).2 (ψ x)).2, hψ]
  let X : Finset (Fin I.card) := Finset.univ.filter fun m => x m ≠ 0
  have hdis : Disjoint (X.image fun m => p (e m)) (X.image fun m => q (e m)) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨m', _, h⟩ := Finset.mem_image.mp hc'
    by_cases hmm : m = m'
    · subst hmm
      exact (hpq _ (heI m)).1 h.symm
    · refine hsep m m' hmm (p (e m)) (by simp) ?_
      rw [← h]; simp
  have hsub : (X.image fun m => p (e m)) ∪ (X.image fun m => q (e m)) ⊆
      Finset.univ.filter fun i => L (ψ x) i ≠ 0 := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
      rw [h1]; exact (Finset.mem_filter.mp hm).2
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
      rw [h2]; exact (Finset.mem_filter.mp hm).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hpinj,
    Finset.card_image_of_injective _ hqinj] at hc
  change 2 * X.card ≤ (Finset.univ.filter fun i => L (ψ x) i ≠ 0).card
  omega

/-- **Lemma 5**, with the paper's hypothesis: `H` has a linear parameterization with `M` disjoint
duplicate coordinate pairs. -/
theorem lemma5 {N k n : ℕ} {f : Cube N → ℝ} {A : AffineSubspaceF2 N} {c : ℝ}
    (hpd : IsPosDef f) (hball : SupportedOnBall k f)
    (hconst : ∀ x : Cube N, memAffine A x → f x = c) (hc : 1 ≤ |c|)
    (L : Cube n →ₗ[ZMod 2] Cube N) (hL : LinearMap.range L = A.2) (I : Finset (Fin n))
    (hdup : DuplicatePairs L I) (hk : 16 ≤ k) (hM_lo : 3 * k ≤ 4 * I.card)
    (hM_hi : I.card ≤ k) :
    1 ≤ 2 * f 0 * Real.exp (-(Real.sqrt (k : ℝ)) / 8) :=
  lemma5_positivity hpd hball hconst hc
    (hasDuplicatePairs L (fun x => hL ▸ LinearMap.mem_range_self L x) I hdup) hk hM_lo hM_hi

/-- **Proposition 3.1**, as stated in the paper: the `z i` are functions on the quotients, none
of them is zero, and the cost uses the exact number of supporting cosets. -/
theorem proposition_3_1 (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N s : ℕ} (_ : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → spectralNorm f ≤ (s : ℝ) →
      ∃ (ℓ : ℕ) (H : Fin ℓ → Submodule (ZMod 2) (Cube N))
        (z : ∀ i, (Cube N ⧸ H i) → ℤ),
        ℓ ≤ 2 * s ∧
        (∀ x, f x = ∑ i, (z i ((H i).mkQ x) : ℝ)) ∧
        (∀ i, 1 ≤ {c | z i c ≠ 0}.ncard) ∧
        ∑ i, Real.log (2 * ({c | z i c ≠ 0}.ncard : ℝ)) ≤ C * (s : ℝ) ^ 3 := by
  obtain ⟨C, hC, h⟩ := IdempotentDecomp.proposition_3_1_grouped_decomp hPFR
  refine ⟨C, by linarith, ?_⟩
  intro N s hs f hf hfs
  obtain ⟨ℓ, gd, hℓ, hcost, _⟩ := h hs f hf hfs
  let J : Finset (Fin ℓ) := Finset.univ.filter fun i => ∃ x, gd.z i x ≠ 0
  let e : Fin J.card → Fin ℓ := fun m => (J.equivFin.symm m).1
  have heJ : ∀ m, ∃ x, gd.z (e m) x ≠ 0 := fun m =>
    (Finset.mem_filter.mp (J.equivFin.symm m).2).2
  have hsum : ∀ F : Fin ℓ → ℝ, ∑ m, F (e m) = ∑ i ∈ J, F i := by
    intro F
    rw [← Finset.sum_coe_sort J F]
    exact Equiv.sum_comp J.equivFin.symm fun j => F j.1
  have hinv : ∀ i x y, x - y ∈ gd.H i → gd.z i x = gd.z i y := by
    intro i x y hxy
    have h1 := gd.invariant i y _ hxy
    rwa [add_sub_cancel] at h1
  let r : ∀ i, (Cube N ⧸ gd.H i) → Cube N := fun i =>
    Function.surjInv (Submodule.mkQ_surjective (gd.H i))
  have hr : ∀ i c, (gd.H i).mkQ (r i c) = c := fun i =>
    Function.surjInv_eq (Submodule.mkQ_surjective (gd.H i))
  have hrx : ∀ i x, gd.z i (r i ((gd.H i).mkQ x)) = gd.z i x := by
    intro i x
    apply hinv
    exact (Submodule.Quotient.eq (gd.H i)).mp (hr i ((gd.H i).mkQ x))
  have hfin : ∀ i, ∃ S : Finset (Cube N), S.card ≤ gd.L i ∧
      {c | gd.z i (r i c) ≠ 0} ⊆ (gd.H i).mkQ '' (S : Set (Cube N)) := by
    intro i
    obtain ⟨S, hS, hcov⟩ := gd.support_cosets_le i
    refine ⟨S, hS, ?_⟩
    intro c hc
    obtain ⟨a, ha, hac⟩ := hcov _ hc
    refine ⟨a, Finset.mem_coe.mpr ha, ?_⟩
    rw [← hr i c]
    exact ((Submodule.Quotient.eq (gd.H i)).mpr hac).symm
  have hle : ∀ i, {c | gd.z i (r i c) ≠ 0}.ncard ≤ gd.L i := by
    intro i
    obtain ⟨S, hS, hsub⟩ := hfin i
    refine le_trans (Set.ncard_le_ncard hsub (S.finite_toSet.image _)) ?_
    refine le_trans (Set.ncard_image_le S.finite_toSet) ?_
    rw [Set.ncard_coe_finset]; exact hS
  have hpos : ∀ m, 1 ≤ {c | gd.z (e m) (r (e m) c) ≠ 0}.ncard := by
    intro m
    obtain ⟨x, hx⟩ := heJ m
    obtain ⟨S, _, hsub⟩ := hfin (e m)
    refine (Set.ncard_pos ((S.finite_toSet.image _).subset hsub)).mpr
      ⟨(gd.H (e m)).mkQ x, ?_⟩
    change gd.z (e m) (r (e m) ((gd.H (e m)).mkQ x)) ≠ 0
    rw [hrx]; exact hx
  refine ⟨J.card, fun m => gd.H (e m), fun m c => gd.z (e m) (r (e m) c), ?_, ?_, hpos, ?_⟩
  · refine le_trans (Finset.card_le_univ J) ?_
    rw [Fintype.card_fin]; exact hℓ
  · intro x
    have h1 : ∀ m, ((gd.z (e m) (r (e m) ((gd.H (e m)).mkQ x)) : ℤ) : ℝ) =
        (gd.z (e m) x : ℝ) := fun m => by rw [hrx]
    rw [Finset.sum_congr rfl fun m _ => h1 m, hsum fun i => (gd.z i x : ℝ), gd.repr x]
    symm
    apply Finset.sum_subset (Finset.subset_univ J)
    intro i _ hi
    have h2 : gd.z i x = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hne⟩)
    rw [h2, Int.cast_zero]
  · refine le_trans ?_ hcost
    have h1 : ∀ m ∈ (Finset.univ : Finset (Fin J.card)),
        Real.log (2 * ({c | gd.z (e m) (r (e m) c) ≠ 0}.ncard : ℝ)) ≤
          Real.log (2 * (gd.L (e m) : ℝ)) := by
      intro m _
      have h2 : (1 : ℝ) ≤ ({c | gd.z (e m) (r (e m) c) ≠ 0}.ncard : ℝ) := by
        exact_mod_cast hpos m
      have h3 : ({c | gd.z (e m) (r (e m) c) ≠ 0}.ncard : ℝ) ≤ (gd.L (e m) : ℝ) := by
        exact_mod_cast hle (e m)
      exact Real.log_le_log (by linarith) (by linarith)
    refine le_trans (Finset.sum_le_sum h1) ?_
    rw [hsum fun i => Real.log (2 * (gd.L i : ℝ))]
    unfold totalLogCost
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    intro i _ _
    have h2 : (1 : ℝ) ≤ (gd.L i : ℝ) := by exact_mod_cast gd.L_pos i
    exact Real.log_nonneg (by linarith)

end BinaryDPGap.PaperForms
