module

public import BinaryDPGap.Prelude

@[expose] public section

/-!
# Core Definitions for Binary DP-Colouring and Fourier Analysis on `F₂^N`

This module defines all combinatorial and harmonic-analytic objects needed across
both Track A (elementary / small exact) and Track B (quantitative PFR-conditional):
  * `Edge`, `IsUniform`, `IsDPMatching`, antipodal completion (`ViolatesAntipodal`,
    `AntipodalCovers`, `CanAntipodalCover`, `mTilde2`),
  * Distinct-support Boolean `k`-CNFs (`ViolatesClause`, `UnaryCovers`,
    `CanUnaryCover`, `mTilde2Prime`),
  * Binary cube `Cube N = Fin N → ZMod 2`, Hamming weight, Hamming ball `B_k`,
    top layer, real sign character `chi`, normalized Fourier transform `fourier`,
    spectral norm `spectralNorm`, positive definiteness `IsPosDef`, integer-valued
    functions `IsIntValued`, affine subspaces, coset averages `cosetAvg`,
    explicit `Finset` sumsets `sumset`, and
  * the explicit `PFRChar2` hypothesis (Track B).
-/

open scoped BigOperators Classical
open Finset

namespace BinaryDPGap

/-! ## 1. Hypergraphs without repeated edges and binary DP-colouring -/

/-- A hyperedge on vertex set `Fin N` (represented as a `Finset`, so edges in a
    `Finset (Edge N)` are automatically distinct without repeated edges). -/
abbrev Edge (N : ℕ) := Finset (Fin N)

/-- A hypergraph `H` is `k`-uniform if every edge has cardinality `k`. -/
def IsUniform {N : ℕ} (k : ℕ) (H : Finset (Edge N)) : Prop :=
  ∀ E ∈ H, E.card = k

/-- A binary DP-matching on an edge `E` is a finite set of forbidden binary words
    on `Fin N` whose restrictions to `E` pairwise differ at every vertex of `E`. -/
def IsDPMatching {N : ℕ} (E : Edge N) (M : Finset (Fin N → Bool)) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, (∃ a ∈ E, u a = v a) → u = v

/-- A vertex colouring `x : Fin N → Bool` violates the antipodal pair `{u, !u}` on `E`. -/
def ViolatesAntipodal {N : ℕ} (E : Edge N) (u : Fin N → Bool) (x : Fin N → Bool) : Prop :=
  (∀ a ∈ E, x a = u a) ∨ (∀ a ∈ E, x a ≠ u a)

/-- Every violation of a matching is also a violation of the antipodal completion
    of any chosen word in the matching. -/
theorem antipodal_completion_strengthens {N : ℕ} {E : Edge N} {M : Finset (Fin N → Bool)}
    (hM : IsDPMatching E M) {u₀ : Fin N → Bool} (hu₀ : u₀ ∈ M)
    {x : Fin N → Bool} (hviol : ∃ u ∈ M, ∀ a ∈ E, x a = u a) :
    ViolatesAntipodal E u₀ x := by
  rcases hviol with ⟨u, huM, hxu⟩
  by_cases hEq : u = u₀
  · left
    intro a ha
    rw [hxu a ha, hEq]
  · right
    intro a ha hEqA
    apply hEq
    exact hM u huM u₀ hu₀ ⟨a, ha, by rw [← hxu a ha, hEqA]⟩

/-- An antipodal DP-constraint system `(H, u)` covers `{0, 1}^N` (i.e., admits no valid
    2-DP-colouring). -/
def AntipodalCovers {N : ℕ} (H : Finset (Edge N)) (u : Edge N → Fin N → Bool) : Prop :=
  ∀ x : Fin N → Bool, ∃ E ∈ H, ViolatesAntipodal E (u E) x

/-- There exists a non-2-DP-colourable `k`-uniform hypergraph (without repeated edges)
    with exactly `m` edges. -/
def CanAntipodalCover (k m : ℕ) : Prop :=
  ∃ (N : ℕ) (H : Finset (Edge N)), H.card = m ∧ IsUniform k H ∧ ∃ u, AntipodalCovers H u

/-- The Bernshteyn–Kostochka parameter `m̃₂(k)`: minimum edge count of a
    non-2-DP-colourable `k`-uniform hypergraph without repeated edges. -/
noncomputable def mTilde2 (k : ℕ) : ℕ :=
  sInf {m : ℕ | CanAntipodalCover k m}

theorem mTilde2_le_of_canCover {k m : ℕ} (h : CanAntipodalCover k m) : mTilde2 k ≤ m :=
  Nat.sInf_le h

theorem le_mTilde2_of_forall {k a m₀ : ℕ} (hex : CanAntipodalCover k m₀)
    (hlb : ∀ m, CanAntipodalCover k m → a ≤ m) : a ≤ mTilde2 k :=
  le_csInf ⟨m₀, hex⟩ hlb

/-! ## 2. Distinct-support Boolean `k`-CNFs (unary families) -/

/-- A truth assignment `x : Fin N → Bool` falsifies the single clause forbidding `u` on `E`. -/
def ViolatesClause {N : ℕ} (E : Edge N) (u : Fin N → Bool) (x : Fin N → Bool) : Prop :=
  ∀ a ∈ E, x a = u a

/-- A distinct-support unary system `(H, u)` is unsatisfiable on `{0, 1}^N`. -/
def UnaryCovers {N : ℕ} (H : Finset (Edge N)) (u : Edge N → Fin N → Bool) : Prop :=
  ∀ x : Fin N → Bool, ∃ E ∈ H, ViolatesClause E (u E) x

/-- There exists an unsatisfiable distinct-support Boolean `k`-CNF with `m` clauses. -/
def CanUnaryCover (k m : ℕ) : Prop :=
  ∃ (N : ℕ) (H : Finset (Edge N)), H.card = m ∧ IsUniform k H ∧ ∃ u, UnaryCovers H u

/-- The Bernshteyn–Kostochka unary parameter `m̃₂'(k)`: minimum number of clauses in an
    unsatisfiable distinct-support Boolean `k`-CNF for `k ≥ 2`. The empty feasible
    set at `k = 1` has natural-number infimum zero. -/
noncomputable def mTilde2Prime (k : ℕ) : ℕ :=
  sInf {m : ℕ | CanUnaryCover k m}

theorem mTilde2Prime_le_of_canCover {k m : ℕ} (h : CanUnaryCover k m) : mTilde2Prime k ≤ m :=
  Nat.sInf_le h

theorem le_mTilde2Prime_of_forall {k a m₀ : ℕ} (hex : CanUnaryCover k m₀)
    (hlb : ∀ m, CanUnaryCover k m → a ≤ m) : a ≤ mTilde2Prime k :=
  le_csInf ⟨m₀, hex⟩ hlb

/-! ## 3. The binary cube `F₂^N`, Hamming balls, and Fourier analysis -/

/-- The `N`-dimensional vector space `F₂^N`. -/
abbrev Cube (N : ℕ) := Fin N → ZMod 2

/-- Hamming weight `|x|` of a binary vector `x ∈ F₂^N`. -/
def hammingWeight {N : ℕ} (x : Cube N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => x i ≠ 0).card

/-- The Hamming ball `B_k = {x ∈ F₂^N : |x| ≤ k}`. -/
def hammingBall (N k : ℕ) : Finset (Cube N) :=
  Finset.univ.filter fun x : Cube N => hammingWeight x ≤ k

/-- The top Hamming layer `{x ∈ F₂^N : |x| = k}`. -/
def topLayer (N k : ℕ) : Finset (Cube N) :=
  Finset.univ.filter fun x : Cube N => hammingWeight x = k

/-- Standard bilinear dot product over `F₂`. -/
def dotMod2 {N : ℕ} (x y : Cube N) : ZMod 2 :=
  ∑ i : Fin N, x i * y i

/-- Real sign character `(-1)^{x · y}` on `F₂^N`. -/
def chi {N : ℕ} (x y : Cube N) : ℝ :=
  if dotMod2 x y = 0 then 1 else -1

private lemma sign_zmod2_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
      (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1) := by
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;> simp [h11]

theorem dotMod2_comm {N : ℕ} (x y : Cube N) : dotMod2 x y = dotMod2 y x := by
  unfold dotMod2
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm (x i) (y i)

theorem dotMod2_zero_left {N : ℕ} (y : Cube N) : dotMod2 0 y = 0 := by
  simp [dotMod2]

theorem dotMod2_zero_right {N : ℕ} (x : Cube N) : dotMod2 x 0 = 0 := by
  simp [dotMod2]

theorem dotMod2_add_left {N : ℕ} (x₁ x₂ y : Cube N) :
    dotMod2 (x₁ + x₂) y = dotMod2 x₁ y + dotMod2 x₂ y := by
  unfold dotMod2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [add_mul]

theorem dotMod2_add_right {N : ℕ} (x y₁ y₂ : Cube N) :
    dotMod2 x (y₁ + y₂) = dotMod2 x y₁ + dotMod2 x y₂ := by
  rw [dotMod2_comm, dotMod2_add_left, dotMod2_comm y₁ x, dotMod2_comm y₂ x]

theorem chi_comm {N : ℕ} (x y : Cube N) : chi x y = chi y x := by
  simp [chi, dotMod2_comm]

theorem chi_zero_left {N : ℕ} (y : Cube N) : chi 0 y = 1 := by
  simp [chi, dotMod2_zero_left]

theorem chi_zero_right {N : ℕ} (x : Cube N) : chi x 0 = 1 := by
  simp [chi, dotMod2_zero_right]

theorem chi_sq {N : ℕ} (x y : Cube N) : chi x y * chi x y = 1 := by
  unfold chi
  split_ifs <;> norm_num

theorem chi_abs {N : ℕ} (x y : Cube N) : |chi x y| = 1 := by
  unfold chi
  split_ifs <;> norm_num

theorem chi_add_left {N : ℕ} (x₁ x₂ y : Cube N) :
    chi (x₁ + x₂) y = chi x₁ y * chi x₂ y := by
  unfold chi
  rw [dotMod2_add_left]
  exact sign_zmod2_add (dotMod2 x₁ y) (dotMod2 x₂ y)

theorem chi_add_right {N : ℕ} (x y₁ y₂ : Cube N) :
    chi x (y₁ + y₂) = chi x y₁ * chi x y₂ := by
  rw [chi_comm, chi_add_left, chi_comm y₁ x, chi_comm y₂ x]

/-- Normalized Fourier coefficient `ĝ(y) = E_x g(x) (-1)^{x · y}`. -/
noncomputable def fourier {N : ℕ} (g : Cube N → ℝ) (y : Cube N) : ℝ :=
  (2 : ℝ)⁻¹ ^ N * ∑ x : Cube N, g x * chi x y

/-- Fourier algebra (`A`-norm / spectral norm) `‖u‖_A = ∑_γ |û(γ)|`. -/
noncomputable def spectralNorm {N : ℕ} (u : Cube N → ℝ) : ℝ :=
  ∑ γ : Cube N, |fourier u γ|

/-- `f` is positive definite if every Fourier coefficient `f̂(y)` is nonnegative. -/
def IsPosDef {N : ℕ} (f : Cube N → ℝ) : Prop :=
  ∀ y : Cube N, 0 ≤ fourier f y

/-- `f : F₂^N → ℝ` is integer-valued. -/
def IsIntValued {N : ℕ} (f : Cube N → ℝ) : Prop :=
  ∀ x : Cube N, ∃ n : ℤ, f x = (n : ℝ)

/-- `f` is supported on the Hamming ball `B_k`. -/
def SupportedOnBall {N : ℕ} (k : ℕ) (f : Cube N → ℝ) : Prop :=
  ∀ x : Cube N, k < hammingWeight x → f x = 0

/-- The top-weight support `{x ∈ F₂^N : |x| = k ∧ f(x) ≠ 0}`. -/
noncomputable def topSupport {N : ℕ} (k : ℕ) (f : Cube N → ℝ) : Finset (Cube N) :=
  (topLayer N k).filter fun x => f x ≠ 0

/-! ## 4. Affine subspaces, coset averages, and explicit sumsets -/

/-- An affine subspace `a + H` of `F₂^N`. -/
abbrev AffineSubspaceF2 (N : ℕ) := Cube N × Submodule (ZMod 2) (Cube N)

/-- Membership in the affine subspace `A = (a, H)`. -/
def memAffine {N : ℕ} (A : AffineSubspaceF2 N) (x : Cube N) : Prop :=
  x - A.1 ∈ A.2

/-- The finite set of points in `A = (a, H)`. -/
noncomputable def affineFinset {N : ℕ} (A : AffineSubspaceF2 N) : Finset (Cube N) :=
  Finset.univ.filter fun x => memAffine A x

/-- Coset average `u_U(x) = E_{y ∈ U} u(x + y)`. -/
noncomputable def cosetAvg {N : ℕ} (U : Submodule (ZMod 2) (Cube N))
    (u : Cube N → ℝ) (x : Cube N) : ℝ :=
  ((Fintype.card U : ℝ))⁻¹ * ∑ y : U, u (x + y.1)

/-- Explicit sumset `A + B` of finite subsets of `F₂^N` (independent of `Pointwise`). -/
def sumset {N : ℕ} (A B : Finset (Cube N)) : Finset (Cube N) :=
  A.biUnion fun a => B.image fun b => a + b

theorem mem_sumset {N : ℕ} {A B : Finset (Cube N)} {z : Cube N} :
    z ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  simp only [sumset, Finset.mem_biUnion, Finset.mem_image]

/-! ## 5. Track B explicit external hypothesis: PFR in characteristic two -/

/-- Explicit hypothesis encoding the Polynomial Freiman–Ruzsa theorem in
    characteristic two (Gowers–Green–Manners–Tao, *Ann. of Math.* 201 (2025), Theorem 1.2):
    there is a polynomial exponent `C_pfr` (Theorem 1.2 of [GGMT] gives `C_pfr = 12`) such
    that any nonempty `Y ⊆ F₂^N` with `|Y + Y| ≤ K |Y|` is covered by at most
    `2 K^{C_pfr}` translates of a linear subspace `V` of size `|V| ≤ |Y|`.

    Track B theorems take `(hPFR : PFRChar2)` as an explicit hypothesis so the package
    introduces no custom axioms. Track A theorems do not depend on `PFRChar2`. The
    library `BinaryDPGapPFR` proves `PFRChar2` from `teorth/pfr`. -/
def PFRChar2 : Prop :=
  ∃ C_pfr : ℕ, ∀ {N : ℕ} (Y : Finset (Cube N)) (K : ℝ),
    Y.Nonempty → 1 ≤ K →
    ((sumset Y Y).card : ℝ) ≤ K * (Y.card : ℝ) →
    ∃ (V : Submodule (ZMod 2) (Cube N)) (T : Finset (Cube N)),
      Fintype.card V ≤ Y.card ∧
      (T.card : ℝ) ≤ 2 * K ^ C_pfr ∧
      ∀ y ∈ Y, ∃ t ∈ T, y - t ∈ V

/-! ## 6. Grouped coset representations, used in Lemma 3 -/

namespace RigidityAndPositivity

/-- A grouped coset representation `f(x) = ∑_{i=1}^ℓ z_i(x + H_i)` of an integer-valued
    function `f : F₂^N → ℝ`, storing each subspace `H_i`, `H_i`-invariant integer quotient
    function `z_i`, and its positive support-coset count `L_i ≥ 1`. -/
structure GroupedDecomp (N : ℕ) (f : Cube N → ℝ) (ℓ : ℕ) where
  H : Fin ℓ → Submodule (ZMod 2) (Cube N)
  z : Fin ℓ → Cube N → ℤ
  L : Fin ℓ → ℕ
  L_pos : ∀ i, 1 ≤ L i
  invariant : ∀ i x h, h ∈ H i → z i (x + h) = z i x
  support_cosets_le : ∀ i, ∃ S : Finset (Cube N), S.card ≤ L i ∧
    ∀ x : Cube N, z i x ≠ 0 → ∃ a ∈ S, x - a ∈ H i
  repr : ∀ x : Cube N, f x = ∑ i : Fin ℓ, (z i x : ℝ)

/-- Bit budget `b_i = ⌈log₂(4 L_i)⌉` in Lemma 3. -/
noncomputable def bitBudget (L : ℕ) : ℕ :=
  Nat.clog 2 (4 * L)

/-- Total extraction-loss exponent `D = 1 + ∑_{i=1}^ℓ (log₂(L_i + 1) + b_i + 1)`. -/
noncomputable def extractionLoss {N ℓ : ℕ} {f : Cube N → ℝ}
    (gd : GroupedDecomp N f ℓ) : ℝ :=
  1 + ∑ i : Fin ℓ, (Real.logb 2 ((gd.L i : ℝ) + 1) + (bitBudget (gd.L i) : ℝ) + 1)

end RigidityAndPositivity

end BinaryDPGap
