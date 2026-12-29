module

public import BinaryDPGap.HarmonicTools

@[expose] public section

/-!
# Section 7: Petridis minimal growth and the Ruzsa span bound

Mathlib provides the Plünnecke–Petridis inequality and Ruzsa's covering lemma for
pointwise sumsets; this file transfers them to the explicit `sumset` of the package and
deduces `|span Y| ≤ 2^(K^4) K |Y|`.
-/

open scoped BigOperators Classical Pointwise
open Finset

namespace BinaryDPGap.SpanBound

open BinaryDPGap.CubeTools BinaryDPGap.HarmonicTools

variable {N : ℕ}

lemma sumset_eq_add (A B : Finset (Cube N)) : sumset A B = A + B := by
  ext z
  rw [mem_sumset, Finset.mem_add]

lemma petridis {K : ℕ} (Y : Finset (Cube N)) (hY : Y.Nonempty)
    (hdoub : (sumset Y Y).card ≤ K * Y.card) :
    (sumset (sumset Y Y) (sumset Y Y)).card ≤ K ^ 4 * Y.card := by
  rw [sumset_eq_add] at hdoub
  simp only [sumset_eq_add]
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_add hY Y 4
  have h4 : 4 • Y = Y + Y + (Y + Y) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]
  rw [h4] at h
  have hpos : (0 : ℚ≥0) < (Y.card : ℚ≥0) := by exact_mod_cast Finset.card_pos.mpr hY
  have hq : ((Y + Y).card : ℚ≥0) / (Y.card : ℚ≥0) ≤ (K : ℚ≥0) := by
    rw [div_le_iff₀ hpos]; exact_mod_cast hdoub
  have h2 : ((Y + Y + (Y + Y)).card : ℚ≥0) ≤ (K : ℚ≥0) ^ 4 * (Y.card : ℚ≥0) :=
    le_trans h (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hq 4) zero_le)
  exact_mod_cast h2

lemma card_sumset_le (A B : Finset (Cube N)) : (sumset A B).card ≤ A.card * B.card := by
  rw [sumset_eq_add]; exact Finset.card_add_le

lemma span_bound {K : ℕ} (Y : Finset (Cube N)) (hY : Y.Nonempty)
    (hdoub : (sumset Y Y).card ≤ K * Y.card) :
    (pts (Submodule.span (ZMod 2) (Y : Set (Cube N)))).card ≤ 2 ^ (K ^ 4) * K * Y.card := by
  have h4 := petridis Y hY hdoub
  have h3 : ((Y + Y + Y + Y).card : ℝ) ≤ ((K : ℝ) ^ 4) * (Y.card : ℝ) := by
    have he : Y + Y + Y + Y = sumset (sumset Y Y) (sumset Y Y) := by
      simp only [sumset_eq_add, add_assoc]
    rw [he]; exact_mod_cast h4
  obtain ⟨F, hF, hFcard, hcov⟩ := Finset.ruzsa_covering_add hY h3
  have hFcard' : F.card ≤ K ^ 4 := by exact_mod_cast hFcard
  set W : Submodule (ZMod 2) (Cube N) := Submodule.span (ZMod 2) (F : Set (Cube N)) with hW
  -- `span F + 2Y` is stable under adding elements of `Y`
  have hstab : ∀ y ∈ Y, ∀ x ∈ sumset (pts W) (sumset Y Y), x + y ∈ sumset (pts W) (sumset Y Y) := by
    intro y hy x hx
    obtain ⟨v, hv, c, hc, rfl⟩ := mem_sumset.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset.mp hc
    have h1 : a + b + y ∈ Y + Y + Y :=
      Finset.add_mem_add (Finset.add_mem_add ha hb) hy
    obtain ⟨f, hf, d, hd, hfd⟩ := Finset.mem_add.mp (hcov h1)
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_sub.mp hd
    refine mem_sumset.mpr ⟨v + f, ?_, p + q, mem_sumset.mpr ⟨p, hp, q, hq, rfl⟩, ?_⟩
    · exact mem_pts.mpr (W.add_mem (mem_pts.mp hv) (Submodule.subset_span hf))
    · rw [add_assoc v (a + b) y, ← hfd, cube_sub_eq_add, add_assoc]
  have hspan : ∀ x ∈ Submodule.span (ZMod 2) (Y : Set (Cube N)),
      ∀ w ∈ sumset (pts W) (sumset Y Y), w + x ∈ sumset (pts W) (sumset Y Y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => intro w hw; exact hstab y hy w hw
    | zero => intro w hw; rwa [add_zero]
    | add x y _ _ ihx ihy =>
      intro w hw
      rw [← add_assoc]; exact ihy _ (ihx w hw)
    | smul c x _ ihx =>
      intro w hw
      rcases zmod2_cases c with rfl | rfl
      · rwa [zero_smul, add_zero]
      · rw [one_smul]; exact ihx w hw
  obtain ⟨y0, hy0⟩ := hY
  have h0 : (0 : Cube N) ∈ sumset (pts W) (sumset Y Y) :=
    mem_sumset.mpr ⟨0, mem_pts.mpr W.zero_mem, 0,
      mem_sumset.mpr ⟨y0, hy0, y0, hy0, cube_add_self y0⟩, add_zero 0⟩
  have hsub : pts (Submodule.span (ZMod 2) (Y : Set (Cube N))) ⊆
      sumset (pts W) (sumset Y Y) := by
    intro x hx
    have := hspan x (mem_pts.mp hx) 0 h0
    rwa [zero_add] at this
  have hWcard : (pts W).card ≤ 2 ^ (K ^ 4) := by
    rw [pts_card_eq_pow]
    apply Nat.pow_le_pow_right (by norm_num)
    exact le_trans (finrank_span_finset_le_card F) hFcard'
  calc (pts (Submodule.span (ZMod 2) (Y : Set (Cube N)))).card
      ≤ (sumset (pts W) (sumset Y Y)).card := Finset.card_le_card hsub
    _ ≤ (pts W).card * (sumset Y Y).card := card_sumset_le _ _
    _ ≤ 2 ^ (K ^ 4) * (K * Y.card) := Nat.mul_le_mul hWcard hdoub
    _ = _ := by ring

end BinaryDPGap.SpanBound
