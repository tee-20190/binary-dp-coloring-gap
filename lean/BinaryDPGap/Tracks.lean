module

public import BinaryDPGap.OuterIteration
public import BinaryDPGap.BSG
public import BinaryDPGap.SpanBound

@[expose] public section

/-!
# The two dense-translate inputs and the resulting decompositions

* Track B: Balog–Szemerédi–Gowers followed by the explicit hypothesis `PFRChar2`.
* Track A: Balog–Szemerédi–Gowers followed by the Petridis–Ruzsa span bound (no hypothesis).
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap.Tracks

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools BinaryDPGap.Energy
open BinaryDPGap.RigidityAndPositivity BinaryDPGap.OuterIteration

/-- Section 3.2, before any Freiman-type input: a large subset of small doubling. -/
lemma small_doubling {N s : ℕ} (hs : 1 ≤ s) (E : Finset (Cube N)) (hne : E.Nonempty)
    (hen : Real.exp (-10 * (s : ℝ)) * (E.card : ℝ) ^ 3 ≤ en E) :
    ∃ Y ⊆ E, Y.Nonempty ∧ Real.exp (-10 * (s : ℝ)) / 8 * (E.card : ℝ) ≤ (Y.card : ℝ) ∧
      ((sumset Y Y).card : ℝ) ≤ Real.exp (130 * (s : ℝ)) * (Y.card : ℝ) := by
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  obtain ⟨Y, hYE, hYne, hY1, hY2⟩ := BSG.bsg E hne (Real.exp_pos _) hen
  refine ⟨Y, hYE, hYne, hY1, ?_⟩
  have h1 : Real.exp (-10 * (s : ℝ)) ^ 10 * Real.exp (100 * (s : ℝ)) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : ((10 : ℕ) : ℝ) * (-10 * (s : ℝ)) + 100 * (s : ℝ) = 0 := by push_cast; ring
    rw [this, Real.exp_zero]
  have h2 : (2 : ℝ) ^ 30 ≤ Real.exp (30 * (s : ℝ)) := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    calc (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h3 _
      _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
      _ ≤ Real.exp (30 * (s : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hY0 : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
  calc ((sumset Y Y).card : ℝ)
      = ((sumset Y Y).card : ℝ) * Real.exp (-10 * (s : ℝ)) ^ 10 * Real.exp (100 * (s : ℝ)) := by
        rw [mul_assoc, h1, mul_one]
    _ ≤ 2 ^ 30 * (Y.card : ℝ) * Real.exp (100 * (s : ℝ)) :=
        mul_le_mul_of_nonneg_right hY2 (Real.exp_pos _).le
    _ ≤ Real.exp (30 * (s : ℝ)) * (Y.card : ℝ) * Real.exp (100 * (s : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right h2 hY0
    _ = Real.exp (130 * (s : ℝ)) * (Y.card : ℝ) := by
        have : Real.exp (130 * (s : ℝ)) =
            Real.exp (30 * (s : ℝ)) * Real.exp (100 * (s : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring

lemma exp_neg_mul_le {c x y : ℝ} (h : x ≤ Real.exp c * y) : Real.exp (-c) * x ≤ y := by
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-c)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1

/-! ## Track B -/

theorem dense_pfr (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N s : ℕ}, 1 ≤ s →
      Dense N s (Real.exp (-C * (s : ℝ))) (Real.exp (-C * (s : ℝ))) := by
  obtain ⟨Cp, hC⟩ := hPFR
  refine ⟨130 * (Cp : ℝ) + 26, by positivity, ?_⟩
  intro N s hs E hne hen
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  obtain ⟨Y, hYE, hYne, hY1, hY2⟩ := small_doubling hs E hne hen
  obtain ⟨V, T, hV, hT, hcov⟩ := hC Y (Real.exp (130 * (s : ℝ))) hYne
    (Real.one_le_exp (by positivity)) hY2
  rw [card_eq_pts] at hV
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hYne
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hYne
    obtain ⟨t, ht, _⟩ := hcov y hy
    exact ⟨t, ht⟩
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTne
  -- the most popular translate
  obtain ⟨t, _, ht⟩ : ∃ t ∈ T, (Y.card : ℝ) / T.card ≤
      ((Y.filter fun y => y - t ∈ V).card : ℝ) := by
    apply Finset.exists_le_of_sum_le hTne
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne']
    have h1 : Y ⊆ T.biUnion fun t => Y.filter fun y => y - t ∈ V := by
      intro y hy
      obtain ⟨t, ht, hyt⟩ := hcov y hy
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hy, hyt⟩⟩
    exact_mod_cast le_trans (Finset.card_le_card h1) Finset.card_biUnion_le
  set P : ℝ := ((Y.filter fun y => y - t ∈ V).card : ℝ) with hP
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hYP : (Y.card : ℝ) ≤ 2 * Real.exp (130 * (Cp : ℝ) * (s : ℝ)) * P := by
    rw [div_le_iff₀ hTpos] at ht
    have h1 : Real.exp (130 * (s : ℝ)) ^ Cp = Real.exp (130 * (Cp : ℝ) * (s : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1] at hT
    calc (Y.card : ℝ) ≤ P * T.card := ht
      _ ≤ P * (2 * Real.exp (130 * (Cp : ℝ) * (s : ℝ))) := mul_le_mul_of_nonneg_left hT hP0
      _ = _ := by ring
  have hPV : P ≤ ((pts V).card : ℝ) := by
    have h1 : (Y.filter fun y => y - t ∈ V).card ≤ (pts V).card := by
      apply Finset.card_le_card_of_injOn (fun y => y - t)
      · intro y hy
        exact Finset.mem_coe.mpr (mem_pts.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2)
      · intro y _ y' _ h
        exact sub_left_injective h
    rw [hP]; exact_mod_cast h1
  have hPE : P ≤ ((E.filter fun x => x - t ∈ V).card : ℝ) := by
    have h1 : (Y.filter fun y => y - t ∈ V).card ≤ (E.filter fun x => x - t ∈ V).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hYE)
    rw [hP]; exact_mod_cast h1
  have hVY : ((pts V).card : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hV
  set c : ℝ := (130 * (Cp : ℝ) + 26) * (s : ℝ) with hc
  have h16 : (16 : ℝ) ≤ Real.exp (16 * (s : ℝ)) := by
    have := Real.add_one_le_exp (16 * (s : ℝ)); linarith
  have hsplit : Real.exp c = Real.exp (130 * (Cp : ℝ) * (s : ℝ)) * Real.exp (10 * (s : ℝ)) *
      Real.exp (16 * (s : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, hc]; congr 1; ring
  have hA0 := Real.exp_pos (130 * (Cp : ℝ) * (s : ℝ))
  have hB1 : 1 ≤ Real.exp (10 * (s : ℝ)) := Real.one_le_exp (by positivity)
  have hneg : -(130 * (Cp : ℝ) + 26) * (s : ℝ) = -c := by rw [hc]; ring
  rw [hneg]
  refine ⟨V, t, ?_, ?_⟩
  · apply exp_neg_mul_le
    have h1 : (E.card : ℝ) ≤ 8 * Real.exp (10 * (s : ℝ)) * (Y.card : ℝ) := by
      have h2 : Real.exp (-10 * (s : ℝ)) * Real.exp (10 * (s : ℝ)) = 1 := by
        rw [← Real.exp_add]
        have : -10 * (s : ℝ) + 10 * (s : ℝ) = 0 := by ring
        rw [this, Real.exp_zero]
      have h3 := mul_le_mul_of_nonneg_left hY1 (by positivity : 0 ≤ 8 * Real.exp (10 * (s : ℝ)))
      calc (E.card : ℝ) = Real.exp (-10 * (s : ℝ)) * Real.exp (10 * (s : ℝ)) * E.card := by
            rw [h2, one_mul]
        _ = 8 * Real.exp (10 * (s : ℝ)) * (Real.exp (-10 * (s : ℝ)) / 8 * E.card) := by ring
        _ ≤ _ := h3
    calc (E.card : ℝ) ≤ 8 * Real.exp (10 * (s : ℝ)) * (Y.card : ℝ) := h1
      _ ≤ 8 * Real.exp (10 * (s : ℝ)) * (2 * Real.exp (130 * (Cp : ℝ) * (s : ℝ)) * P) :=
          mul_le_mul_of_nonneg_left hYP (by positivity)
      _ = Real.exp (130 * (Cp : ℝ) * (s : ℝ)) * Real.exp (10 * (s : ℝ)) * 16 * P := by ring
      _ ≤ Real.exp (130 * (Cp : ℝ) * (s : ℝ)) * Real.exp (10 * (s : ℝ)) *
          Real.exp (16 * (s : ℝ)) * (pts V).card := by
          apply mul_le_mul _ hPV hP0 (by positivity)
          exact mul_le_mul_of_nonneg_left h16 (by positivity)
      _ = Real.exp c * (pts V).card := by rw [hsplit]
  · apply exp_neg_mul_le
    calc ((pts V).card : ℝ) ≤ Y.card := hVY
      _ ≤ 2 * Real.exp (130 * (Cp : ℝ) * (s : ℝ)) * P := hYP
      _ = Real.exp (130 * (Cp : ℝ) * (s : ℝ)) * 1 * 2 * P := by ring
      _ ≤ Real.exp (130 * (Cp : ℝ) * (s : ℝ)) * Real.exp (10 * (s : ℝ)) *
          Real.exp (16 * (s : ℝ)) * ((E.filter fun x => x - t ∈ V).card : ℝ) := by
          apply mul_le_mul _ hPE hP0 (by positivity)
          apply mul_le_mul _ (by linarith) (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_left hB1 hA0.le
      _ = _ := by rw [hsplit]

theorem decomp_pfr (hPFR : PFRChar2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N s : ℕ} (_ : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → spectralNorm f ≤ (s : ℝ) →
      ∃ (ℓ : ℕ) (gd : GroupedDecomp N f ℓ),
        ℓ ≤ 2 * s ∧
        totalLogCost gd ≤ C * (s : ℝ) ^ 3 ∧
        extractionLoss gd ≤ C * (s : ℝ) ^ 3 := by
  obtain ⟨C0, hC0, hD⟩ := dense_pfr hPFR
  set B : ℝ := 6 + 2 * C0 + 1024 * (C0 + 104) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨1 + 8 * B, by linarith, ?_⟩
  intro N s hs f hf hfs
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < (s : ℝ) := by linarith
  have hη1 : Real.exp (-C0 * (s : ℝ)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have := mul_pos hC0 hs0
    linarith
  obtain ⟨ℓ, gd, hℓ, hcost⟩ := grouped_decomp (N := N) hs (p := (C0 + 104) * s)
    (η := Real.exp (-C0 * (s : ℝ))) (θ := Real.exp (-C0 * (s : ℝ)))
    (by have := mul_pos hC0 hs0; linarith) (Real.exp_pos _) hη1
    (Real.exp_lt_exp.mpr (by linarith)) (hD hs) f hf hfs
  have hlog : Real.log (4 / Real.exp (-C0 * (s : ℝ))) ≤ 3 + C0 * s := by
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hs2 : (s : ℝ) ≤ (s : ℝ) ^ 3 := le_self_pow₀ hsr (by norm_num)
  have hs3 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := pow_le_pow_right₀ hsr (by norm_num)
  have h13 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hsr
  have htot : totalLogCost gd ≤ B * (s : ℝ) ^ 3 := by
    refine le_trans hcost ?_
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * s)
    have h2 := mul_le_mul_of_nonneg_left hs3 (by positivity : (0 : ℝ) ≤ 2 * C0)
    have e1 : 2 * (s : ℝ) * (3 + C0 * s) = 6 * s + 2 * C0 * (s : ℝ) ^ 2 := by ring
    have e2 : 1024 * ((C0 + 104) * (s : ℝ)) * s * s = 1024 * (C0 + 104) * (s : ℝ) ^ 3 := by ring
    have e3 : B * (s : ℝ) ^ 3 = 6 * (s : ℝ) ^ 3 + 2 * C0 * (s : ℝ) ^ 3 +
        1024 * (C0 + 104) * (s : ℝ) ^ 3 := by rw [hB]; ring
    rw [e1] at h1
    rw [e2, e3]
    linarith
  have hBs : 0 ≤ B * (s : ℝ) ^ 3 := by positivity
  have e4 : (1 + 8 * B) * (s : ℝ) ^ 3 = (s : ℝ) ^ 3 + 8 * (B * (s : ℝ) ^ 3) := by ring
  refine ⟨ℓ, gd, hℓ, ?_, ?_⟩
  · rw [e4]; linarith
  · rw [e4]
    have := loss_le gd
    linarith

/-! ## Track A -/

theorem decomp_elementary :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N s : ℕ} (_ : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → spectralNorm f ≤ (s : ℝ) →
      ∃ (ℓ : ℕ) (gd : GroupedDecomp N f ℓ),
        ℓ ≤ 2 * s ∧
        extractionLoss gd ≤ Real.exp (C * (s : ℝ)) := by
  refine ⟨870000, by norm_num, ?_⟩
  intro N s hs f hf hfs
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < (s : ℝ) := by linarith
  set K : ℕ := ⌈Real.exp (130 * (s : ℝ))⌉₊ with hK
  have hKlow : Real.exp (130 * (s : ℝ)) ≤ (K : ℝ) := Nat.le_ceil _
  have hK1r : (1 : ℝ) ≤ (K : ℝ) := le_trans (Real.one_le_exp (by positivity)) hKlow
  have hK1 : 1 ≤ K := by exact_mod_cast hK1r
  have hKup : (K : ℝ) ≤ Real.exp (131 * (s : ℝ)) := by
    have h1 : (K : ℝ) < Real.exp (130 * (s : ℝ)) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (130 * (s : ℝ)) := Real.one_le_exp (by positivity)
    have h3 : (2 : ℝ) ≤ Real.exp (s : ℝ) := by
      have := Real.add_one_le_exp (s : ℝ); linarith
    have h4 : Real.exp (131 * (s : ℝ)) = Real.exp (s : ℝ) * Real.exp (130 * (s : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (130 * (s : ℝ))).le
    linarith
  set θ : ℝ := ((2 : ℝ) ^ (K ^ 4) * K)⁻¹ with hθ
  have hKpos : (0 : ℝ) < (2 : ℝ) ^ (K ^ 4) * K := by positivity
  set p : ℝ := 2 * (K : ℝ) ^ 4 + 104 * s with hp
  have hK4 : (0 : ℝ) ≤ (K : ℝ) ^ 4 := by positivity
  have hpθ : Real.exp (-p) < θ := by
    rw [Real.exp_neg, hθ]
    apply inv_strictAnti₀ hKpos
    have h1 : (2 : ℝ) ^ (K ^ 4) ≤ Real.exp ((K : ℝ) ^ 4) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (2 : ℝ) ^ (K ^ 4) ≤ (Real.exp 1) ^ (K ^ 4) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp ((K : ℝ) ^ 4) := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
    have h2 : (K : ℝ) ≤ Real.exp ((K : ℝ) ^ 4) := by
      have h3 := Real.add_one_le_exp ((K : ℝ) ^ 4)
      have h4 : (K : ℝ) ≤ (K : ℝ) ^ 4 := le_self_pow₀ hK1r (by norm_num)
      linarith
    calc (2 : ℝ) ^ (K ^ 4) * K ≤ Real.exp ((K : ℝ) ^ 4) * Real.exp ((K : ℝ) ^ 4) :=
          mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
      _ = Real.exp (2 * (K : ℝ) ^ 4) := by rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp p := Real.exp_lt_exp.mpr (by rw [hp]; linarith)
  have hD : Dense N s (Real.exp (-10 * (s : ℝ)) / 8) θ := by
    intro E hne hen
    obtain ⟨Y, hYE, hYne, hY1, hY2⟩ := small_doubling hs E hne hen
    have hdoub : (sumset Y Y).card ≤ K * Y.card := by
      have h1 : ((sumset Y Y).card : ℝ) ≤ (K : ℝ) * (Y.card : ℝ) :=
        le_trans hY2 (mul_le_mul_of_nonneg_right hKlow (Nat.cast_nonneg _))
      exact_mod_cast h1
    have hspan := SpanBound.span_bound Y hYne hdoub
    set V : Submodule (ZMod 2) (Cube N) := Submodule.span (ZMod 2) (Y : Set (Cube N)) with hV
    have hYV : ∀ y ∈ Y, y ∈ V := fun y hy => Submodule.subset_span (Finset.mem_coe.mpr hy)
    refine ⟨V, 0, ?_, ?_⟩
    · refine le_trans hY1 ?_
      have h1 : Y.card ≤ (pts V).card :=
        Finset.card_le_card fun y hy => mem_pts.mpr (hYV y hy)
      exact_mod_cast h1
    · have h1 : ((pts V).card : ℝ) ≤ (2 : ℝ) ^ (K ^ 4) * K * Y.card := by exact_mod_cast hspan
      have h2 : Y.card ≤ (E.filter fun x => x - 0 ∈ V).card := by
        apply Finset.card_le_card
        intro y hy
        refine Finset.mem_filter.mpr ⟨hYE hy, ?_⟩
        rw [sub_zero]; exact hYV y hy
      have h3 : (Y.card : ℝ) ≤ ((E.filter fun x => x - 0 ∈ V).card : ℝ) := by exact_mod_cast h2
      refine le_trans ?_ h3
      rw [hθ, inv_mul_le_iff₀ hKpos]
      exact h1
  have hη1 : Real.exp (-10 * (s : ℝ)) / 8 ≤ 1 := by
    have : Real.exp (-10 * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨ℓ, gd, hℓ, hcost⟩ := grouped_decomp (N := N) hs (p := p)
    (η := Real.exp (-10 * (s : ℝ)) / 8) (θ := θ)
    (by rw [hp]; linarith) (by positivity) hη1 hpθ hD f hf hfs
  refine ⟨ℓ, gd, hℓ, ?_⟩
  have hlog : Real.log (4 / (Real.exp (-10 * (s : ℝ)) / 8)) ≤ 41 * s := by
    have e : 4 / (Real.exp (-10 * (s : ℝ)) / 8) = 32 / Real.exp (-10 * (s : ℝ)) := by
      have := (Real.exp_pos (-10 * (s : ℝ))).ne'
      field_simp; norm_num
    rw [e, Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)
    linarith
  set X : ℝ := Real.exp (524 * (s : ℝ)) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hK4up : (K : ℝ) ^ 4 ≤ X := by
    calc (K : ℝ) ^ 4 ≤ (Real.exp (131 * (s : ℝ))) ^ 4 :=
          pow_le_pow_left₀ (by linarith) hKup 4
      _ = X := by rw [← Real.exp_nat_mul, hX]; congr 1; push_cast; ring
  have hsX : (s : ℝ) ≤ X := by
    have := Real.add_one_le_exp (524 * (s : ℝ)); linarith
  have hpX : p ≤ 106 * X := by rw [hp]; linarith
  have hsq : (s : ℝ) ^ 2 ≤ Real.exp (2 * (s : ℝ)) := by
    have h1 := Real.add_one_le_exp (s : ℝ)
    have h2 : Real.exp (2 * (s : ℝ)) = Real.exp s ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; rfl
    rw [h2]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have htot : totalLogCost gd ≤ 108626 * (X * Real.exp (2 * (s : ℝ))) := by
    refine le_trans hcost ?_
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * s)
    have h2 := mul_le_mul_of_nonneg_right hpX (by positivity : (0 : ℝ) ≤ 1024 * (s : ℝ) ^ 2)
    have h3 : (s : ℝ) ^ 2 ≤ X * (s : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hX1
    have h4 : X * (s : ℝ) ^ 2 ≤ X * Real.exp (2 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    have e1 : 2 * (s : ℝ) * (41 * s) = 82 * (s : ℝ) ^ 2 := by ring
    have e2 : 1024 * p * (s : ℝ) * s = p * (1024 * (s : ℝ) ^ 2) := by ring
    have e3 : 106 * X * (1024 * (s : ℝ) ^ 2) = 108544 * (X * (s : ℝ) ^ 2) := by ring
    rw [e1] at h1
    rw [e3] at h2
    rw [e2]
    linarith
  have hXE : 1 ≤ X * Real.exp (2 * (s : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * (s : ℝ)) := Real.one_le_exp (by positivity)
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ X * Real.exp (2 * (s : ℝ)) := mul_le_mul hX1 h1 (by norm_num) (by linarith)
  have hbig : (869009 : ℝ) ≤ Real.exp (869474 * (s : ℝ)) := by
    have := Real.add_one_le_exp (869474 * (s : ℝ)); linarith
  calc extractionLoss gd ≤ 1 + 8 * totalLogCost gd := loss_le gd
    _ ≤ 869009 * (X * Real.exp (2 * (s : ℝ))) := by linarith
    _ ≤ Real.exp (869474 * (s : ℝ)) * (X * Real.exp (2 * (s : ℝ))) :=
        mul_le_mul_of_nonneg_right hbig (by linarith)
    _ = Real.exp (870000 * (s : ℝ)) := by
        rw [hX, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

end BinaryDPGap.Tracks
