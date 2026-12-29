module

public import Mathlib

/-!
# The gap above the first-moment bound for binary DP-colouring

A `k`-uniform hypergraph is 2-DP-colourable if, however one forbids a matching of binary words on
each edge, some assignment of two colours avoids all of them. Counting shows that a hypergraph with
fewer than `2^(k-1)` edges is 2-DP-colourable. Bernshteyn and Kostochka (*DP-colorings of
hypergraphs*, arXiv:1807.08178v4) conjectured that the minimum number `mTilde2 k` of edges in a
hypergraph without repeated edges that is not 2-DP-colourable can exceed `2^(k-1)` by an arbitrarily
large amount. Their Problem 1.19 asks (i) whether the excess is ever positive for odd `k`, (ii)
whether it can reach two, and (iii) whether its limit superior is infinite. Potapov
(arXiv:1905.04461v5) answered (i) negatively. The statements below answer (ii) and (iii)
affirmatively and prove the conjecture, with a cube-root rate for even `k`.

`mTilde2Prime k` is the analogous minimum for unsatisfiable `k`-CNFs whose clauses have pairwise
distinct variable sets.

The declarations in `Unconditional` have no hypothesis beyond those displayed. Their proofs use the
formalization `teorth/pfr` of the theorem of Gowers, Green, Manners and Tao. The declarations with
an argument `hPFR : PFRChar2` are the same bounds proved without that library. All others use
neither. Constants `C` and `c` are asserted to exist and are not computed. Every `sorry` here is a
deliberate hole of this statement file. The proofs are in the library imported by `Solution`.
-/

@[expose] public section
open scoped BigOperators Classical
open Finset Matrix

namespace BinaryDPGap

/-! ## Definitions -/

/-- An edge is a finite set of labelled vertices. -/
abbrev Edge (N : ℕ) := Finset (Fin N)

/-- Every edge has exactly `k` vertices. The family `H` is a set, so no edge is repeated. -/
def IsUniform {N : ℕ} (k : ℕ) (H : Finset (Edge N)) : Prop :=
  ∀ E ∈ H, E.card = k

/-- The forbidden words on one edge form a matching: two different words disagree at every vertex
of the edge. -/
def IsDPMatching {N : ℕ} (E : Edge N) (M : Finset (Fin N → Bool)) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, (∃ a ∈ E, u a = v a) → u = v

namespace Headline

/-- Every edge carries a matching of forbidden words. -/
def IsDPSystem {N : ℕ} (H : Finset (Edge N)) (M : Edge N → Finset (Fin N → Bool)) : Prop :=
  ∀ E ∈ H, IsDPMatching E (M E)

/-- The assignment `x` avoids every forbidden word on every edge. -/
def IsColouring {N : ℕ} (H : Finset (Edge N)) (M : Edge N → Finset (Fin N → Bool))
    (x : Fin N → Bool) : Prop :=
  ∀ E ∈ H, ∀ u ∈ M E, ∃ a ∈ E, x a ≠ u a

/-- `H` is 2-DP-colourable: every system of matchings has an avoiding assignment. -/
def IsTwoDPColourable {N : ℕ} (H : Finset (Edge N)) : Prop :=
  ∀ M, IsDPSystem H M → ∃ x, IsColouring H M x

end Headline

/-- On the edge, the assignment equals the chosen word or its Boolean complement. -/
def ViolatesAntipodal {N : ℕ} (E : Edge N) (u : Fin N → Bool) (x : Fin N → Bool) : Prop :=
  (∀ a ∈ E, x a = u a) ∨ (∀ a ∈ E, x a ≠ u a)

/-- One antipodal pair is forbidden on each edge, and every assignment violates some edge. -/
def AntipodalCovers {N : ℕ} (H : Finset (Edge N)) (u : Edge N → Fin N → Bool) : Prop :=
  ∀ x : Fin N → Bool, ∃ E ∈ H, ViolatesAntipodal E (u E) x

/-- Some `k`-uniform family of exactly `m` distinct edges has an antipodal system with no valid
assignment. By `Headline.not_colourable_iff` this says that it is not 2-DP-colourable. -/
def CanAntipodalCover (k m : ℕ) : Prop :=
  ∃ (N : ℕ) (H : Finset (Edge N)), H.card = m ∧ IsUniform k H ∧ ∃ u, AntipodalCovers H u

/-- The minimum number of edges of a `k`-uniform hypergraph without repeated edges that is not
2-DP-colourable. `Headline.mTilde2_mem` shows that the minimum exists for `k ≥ 1`. -/
noncomputable def mTilde2 (k : ℕ) : ℕ :=
  sInf {m : ℕ | CanAntipodalCover k m}

/-- A clause is falsified when the assignment equals its forbidden word on the edge. -/
def ViolatesClause {N : ℕ} (E : Edge N) (u : Fin N → Bool) (x : Fin N → Bool) : Prop :=
  ∀ a ∈ E, x a = u a

/-- One clause on each edge, and every assignment falsifies some clause. -/
def UnaryCovers {N : ℕ} (H : Finset (Edge N)) (u : Edge N → Fin N → Bool) : Prop :=
  ∀ x : Fin N → Bool, ∃ E ∈ H, ViolatesClause E (u E) x

/-- There is an unsatisfiable `k`-CNF with `m` clauses on pairwise distinct variable sets. -/
def CanUnaryCover (k m : ℕ) : Prop :=
  ∃ (N : ℕ) (H : Finset (Edge N)), H.card = m ∧ IsUniform k H ∧ ∃ u, UnaryCovers H u

/-- The minimum number of clauses of such a CNF. `Headline.mTilde2Prime_mem` shows that it exists
for `k ≥ 2`. At `k = 1` there is none, and the natural-number infimum is zero. -/
noncomputable def mTilde2Prime (k : ℕ) : ℕ :=
  sInf {m : ℕ | CanUnaryCover k m}

/-- The vector space `F₂^N`. -/
abbrev Cube (N : ℕ) := Fin N → ZMod 2

/-- The number of nonzero coordinates. -/
def hammingWeight {N : ℕ} (x : Cube N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => x i ≠ 0).card

/-- The vectors of Hamming weight at most `k`. No statement below uses it. It is included because the
library declares it here, and the comparison covers compiler-generated helper lemmas. -/
def hammingBall (N k : ℕ) : Finset (Cube N) :=
  Finset.univ.filter fun x : Cube N => hammingWeight x ≤ k

/-- The vectors of Hamming weight exactly `k`. -/
def topLayer (N k : ℕ) : Finset (Cube N) :=
  Finset.univ.filter fun x : Cube N => hammingWeight x = k

/-- The dot product over `F₂`. -/
def dotMod2 {N : ℕ} (x y : Cube N) : ZMod 2 :=
  ∑ i : Fin N, x i * y i

/-- The real character `(-1)^(x · y)`. -/
def chi {N : ℕ} (x y : Cube N) : ℝ :=
  if dotMod2 x y = 0 then 1 else -1

/-- The Fourier coefficient, normalized by `2^(-N)`. -/
noncomputable def fourier {N : ℕ} (g : Cube N → ℝ) (y : Cube N) : ℝ :=
  (2 : ℝ)⁻¹ ^ N * ∑ x : Cube N, g x * chi x y

/-- The sum of the absolute values of the Fourier coefficients. -/
noncomputable def spectralNorm {N : ℕ} (u : Cube N → ℝ) : ℝ :=
  ∑ γ : Cube N, |fourier u γ|

/-- Positive definite: every Fourier coefficient is nonnegative. -/
def IsPosDef {N : ℕ} (f : Cube N → ℝ) : Prop :=
  ∀ y : Cube N, 0 ≤ fourier f y

/-- Every value is an integer. -/
def IsIntValued {N : ℕ} (f : Cube N → ℝ) : Prop :=
  ∀ x : Cube N, ∃ n : ℤ, f x = (n : ℝ)

/-- The function vanishes at every vector of weight greater than `k`. -/
def SupportedOnBall {N : ℕ} (k : ℕ) (f : Cube N → ℝ) : Prop :=
  ∀ x : Cube N, k < hammingWeight x → f x = 0

/-- The points of weight exactly `k` where the function is nonzero. -/
noncomputable def topSupport {N : ℕ} (k : ℕ) (f : Cube N → ℝ) : Finset (Cube N) :=
  (topLayer N k).filter fun x => f x ≠ 0

/-- An affine subspace `a + H`, given by a point and a linear subspace. -/
abbrev AffineSubspaceF2 (N : ℕ) := Cube N × Submodule (ZMod 2) (Cube N)

/-- Membership in `a + H`. -/
def memAffine {N : ℕ} (A : AffineSubspaceF2 N) (x : Cube N) : Prop :=
  x - A.1 ∈ A.2

/-- The points of `a + H`. -/
noncomputable def affineFinset {N : ℕ} (A : AffineSubspaceF2 N) : Finset (Cube N) :=
  Finset.univ.filter fun x => memAffine A x

/-- All sums of one element from each set. -/
def sumset {N : ℕ} (A B : Finset (Cube N)) : Finset (Cube N) :=
  A.biUnion fun a => B.image fun b => a + b

/-- The polynomial Freiman–Ruzsa theorem in characteristic two, with one exponent for all dimensions.
Gowers, Green, Manners and Tao (Theorem 1.2) prove it with exponent 12. -/
def PFRChar2 : Prop :=
  ∃ C_pfr : ℕ, ∀ {N : ℕ} (Y : Finset (Cube N)) (K : ℝ),
    Y.Nonempty → 1 ≤ K →
    ((sumset Y Y).card : ℝ) ≤ K * (Y.card : ℝ) →
    ∃ (V : Submodule (ZMod 2) (Cube N)) (T : Finset (Cube N)),
      Fintype.card V ≤ Y.card ∧
      (T.card : ℝ) ≤ 2 * K ^ C_pfr ∧
      ∀ y ∈ Y, ∃ t ∈ T, y - t ∈ V

namespace SmallExact

/-- The 3×3 matrix with zeros on the diagonal and ones elsewhere. -/
def V3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j then 0 else 1

/-- The signed companion of `V3` for a cyclic orientation. -/
def W3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else -1

end SmallExact

namespace RigidityAndPositivity

/-- A representation `f(x) = ∑ i, z i x` in which `z i` is integer-valued, invariant under the subspace
`H i`, and supported on at most `L i` cosets of it. -/
structure GroupedDecomp (N : ℕ) (f : Cube N → ℝ) (ℓ : ℕ) where
  H : Fin ℓ → Submodule (ZMod 2) (Cube N)
  z : Fin ℓ → Cube N → ℤ
  L : Fin ℓ → ℕ
  L_pos : ∀ i, 1 ≤ L i
  invariant : ∀ i x h, h ∈ H i → z i (x + h) = z i x
  support_cosets_le : ∀ i, ∃ S : Finset (Cube N), S.card ≤ L i ∧
    ∀ x : Cube N, z i x ≠ 0 → ∃ a ∈ S, x - a ∈ H i
  repr : ∀ x : Cube N, f x = ∑ i : Fin ℓ, (z i x : ℝ)

/-- The number of random bits `⌈log₂(4 L)⌉` used in Lemma 3. -/
noncomputable def bitBudget (L : ℕ) : ℕ :=
  Nat.clog 2 (4 * L)

/-- The exponent `D = 1 + ∑ i, (log₂(L i + 1) + ⌈log₂(4 L i)⌉ + 1)` of Section 6. -/
noncomputable def extractionLoss {N ℓ : ℕ} {f : Cube N → ℝ}
    (gd : GroupedDecomp N f ℓ) : ℝ :=
  1 + ∑ i : Fin ℓ, (Real.logb 2 ((gd.L i : ℝ) + 1) + (bitBudget (gd.L i) : ℝ) + 1)

end RigidityAndPositivity

namespace PaperForms

/-- For each input bit in `I` there are two distinct output coordinates of `L` equal to that bit, and
the pairs are pairwise disjoint. -/
def DuplicatePairs {N n : ℕ} (L : Cube n →ₗ[ZMod 2] Cube N) (I : Finset (Fin n)) : Prop :=
  ∃ p q : Fin n → Fin N,
    (∀ i ∈ I, p i ≠ q i ∧ ∀ x, L x (p i) = x i ∧ L x (q i) = x i) ∧
    (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint ({p i, q i} : Finset (Fin N)) {p i', q i'})

end PaperForms

open RigidityAndPositivity

/-! ## Principal results -/

namespace Headline

/-- **The Bernshteyn–Kostochka conjecture**, and part (iii) of their Problem 1.19. The excess of the
minimum over `2^(k-1)` tends to infinity along even `k`. The proof is elementary. -/
theorem mTilde2_divergence :
    ∀ M : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Even k → 2 ^ (k - 1) + M ≤ mTilde2 k := by sorry

/-- **Theorem 6, quantitative form.** An elementary logarithmic lower bound for the excess. -/
theorem mTilde2_log_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 4 ≤ k → Even k →
      (2 : ℝ) ^ (k - 1) + max 2 (c * Real.log k) ≤ (mTilde2 k : ℝ) := by sorry

end Headline

namespace Unconditional

/-- **Main bound for DP-colouring.** The excess is at least `max {2, c k^(1/3)}` for even `k ≥ 4`. -/
theorem mTilde2_cubic_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 4 ≤ k → Even k →
      (2 : ℝ) ^ (k - 1) + max 2 (c * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ (mTilde2 k : ℝ) := by sorry

/-- **Main bound for CNFs on distinct variable sets**, for every `k ≥ 2` of either parity. -/
theorem mTilde2Prime_cubic_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
      (2 : ℝ) ^ k + max 2 (c * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ (mTilde2Prime k : ℝ) := by sorry

end Unconditional

namespace MainTheorems

/-- **Theorem 7, exact value.** The minimum at `k = 4` is 10. The witness and the lower bound are stated
separately from the infimum. -/
theorem theorem7_exact_k4 :
    CanAntipodalCover 4 10 ∧ (∀ m : ℕ, CanAntipodalCover 4 m → 10 ≤ m) ∧ mTilde2 4 = 10 := by sorry

/-- **Theorem 7**, and part (ii) of Problem 1.19. The excess is at least two for every even `k ≥ 4`. -/
theorem theorem7_dp_excess_ge_two {k m : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (h : CanAntipodalCover k m) : 2 ^ (k - 1) + 2 ≤ m := by sorry

/-- **Corollary 8, exact value.** The minimum for 2-CNFs on distinct variable pairs is 6. -/
theorem corollary8_exact_k2 :
    CanUnaryCover 2 6 ∧ (∀ m : ℕ, CanUnaryCover 2 m → 6 ≤ m) ∧ mTilde2Prime 2 = 6 := by sorry

/-- **Corollary 8, excess at least two**, for every `k ≥ 2`. -/
theorem corollary8_cnf_excess_ge_two {k m : ℕ} (hk : 2 ≤ k)
    (h : CanUnaryCover k m) : 2 ^ k + 2 ≤ m := by sorry

end MainTheorems

/-! ## What the two minima mean -/

namespace Headline

/-- Failure of 2-DP-colourability for arbitrary matchings is the same as having an antipodal system
with no valid assignment. -/
theorem not_colourable_iff {N : ℕ} (H : Finset (Edge N)) :
    ¬ IsTwoDPColourable H ↔ ∃ u, AntipodalCovers H u := by sorry

/-- `mTilde2 k` is the minimum over hypergraphs that are not 2-DP-colourable. -/
theorem mTilde2_eq (k : ℕ) :
    mTilde2 k = sInf {m : ℕ | ∃ (N : ℕ) (H : Finset (Edge N)),
      H.card = m ∧ IsUniform k H ∧ ¬ IsTwoDPColourable H} := by sorry

/-- The minimum defining `mTilde2 k` is attained. -/
theorem mTilde2_mem {k : ℕ} (hk : 1 ≤ k) : CanAntipodalCover k (mTilde2 k) := by sorry

/-- The minimum defining `mTilde2Prime k` is attained. -/
theorem mTilde2Prime_mem {k : ℕ} (hk : 2 ≤ k) : CanUnaryCover k (mTilde2Prime k) := by sorry

end Headline

/-! ## Inequalities for every obstruction -/

namespace Unconditional

/-- **Theorem 1.** For even `k ≥ 2` every obstruction with `m` edges has positive excess `s`, and
`k ≤ C s³`. -/
theorem theorem1_dp_cubic_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m : ℕ}, 2 ≤ k → Even k → CanAntipodalCover k m →
      2 ^ (k - 1) < m ∧ (k : ℝ) ≤ C * ((m - 2 ^ (k - 1) : ℕ) : ℝ) ^ 3 := by sorry

/-- **Theorem 2.** The Fourier-analytic core. If an integer-valued positive definite function supported
on weights at most `k` is nonzero at half of `2^k` or more points of weight `k`, then `k ≤ C f(0)³`. -/
theorem theorem2_fourier_cubic_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ {N k s : ℕ} (_ : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → IsPosDef f → SupportedOnBall k f →
      f 0 = (s : ℝ) →
      2 ^ (k - 1) ≤ (topSupport k f).card →
      (k : ℝ) ≤ C * (s : ℝ) ^ 3 := by sorry

/-- **Corollary 8, cubic form**, for every unsatisfiable CNF of the stated kind. -/
theorem corollary8_cnf_cubic_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m : ℕ}, 2 ≤ k → CanUnaryCover k m →
      2 ^ k + 2 ≤ m ∧ (k : ℝ) ≤ C * ((m - 2 ^ k : ℕ) : ℝ) ^ 3 := by sorry

end Unconditional

namespace MainTheorems

/-- **Theorem 6.** The elementary counterpart of Theorem 2, with `k ≤ exp(C f(0))`. -/
theorem theorem6_elementary_fourier_log_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ {N k s : ℕ} (hs : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → IsPosDef f → SupportedOnBall k f →
      f 0 = (s : ℝ) →
      2 ^ (k - 1) ≤ (topSupport k f).card →
      (k : ℝ) ≤ Real.exp (C * (s : ℝ)) := by sorry

/-- **Theorem 6**, divergence for every obstruction, not only the smallest one. -/
theorem theorem6_elementary_dp_divergence :
    ∀ M : ℕ, ∃ k₀ : ℕ, ∀ {k m : ℕ}, k₀ ≤ k → Even k → CanAntipodalCover k m →
      2 ^ (k - 1) + M ≤ m := by sorry

end MainTheorems

/-! ## Structural results used in the proof -/

namespace Unconditional

/-- **Proposition 3.1.** An integer-valued function of spectral norm at most `s` is a sum of at most `2s`
integer-valued functions on quotients, with total logarithmic cost at most `C s³`. -/
theorem proposition_3_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ {N s : ℕ} (_ : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → spectralNorm f ≤ (s : ℝ) →
      ∃ (ℓ : ℕ) (H : Fin ℓ → Submodule (ZMod 2) (Cube N))
        (z : ∀ i, (Cube N ⧸ H i) → ℤ),
        ℓ ≤ 2 * s ∧
        (∀ x, f x = ∑ i, (z i ((H i).mkQ x) : ℝ)) ∧
        (∀ i, 1 ≤ {c | z i c ≠ 0}.ncard) ∧
        ∑ i, Real.log (2 * ({c | z i c ≠ 0}.ncard : ℝ)) ≤ C * (s : ℝ) ^ 3 := by sorry

end Unconditional

namespace RigidityAndPositivity

/-- **Lemma 3.** Extraction of an affine subspace on which `f` is a nonzero constant and which keeps a
controlled share of `T`. -/
theorem lemma3_extraction {N ℓ : ℕ} {f : Cube N → ℝ} (gd : GroupedDecomp N f ℓ)
    (T : Finset (Cube N)) (hT_ne : T.Nonempty) (hT_supp : ∀ x ∈ T, f x ≠ 0) :
    ∃ (A : AffineSubspaceF2 N) (c : ℝ),
      c ≠ 0 ∧
      (∀ x : Cube N, memAffine A x → f x = c) ∧
      (T.card : ℝ) * (2 : ℝ) ^ (-(extractionLoss gd - 1)) ≤
        ((affineFinset A ∩ T).card : ℝ) := by sorry

end RigidityAndPositivity

namespace PaperForms

/-- **Lemma 4.** An affine subspace of the ball of radius `k` with `2^(k-D)` points of weight `k` has a
linear parameterization in which all but `1300 D` of `k` bits are duplicated. -/
theorem lemma4 {N k : ℕ} {A : AffineSubspaceF2 N} {D : ℝ} (hD : 1 ≤ D)
    (hball : ∀ x : Cube N, memAffine A x → hammingWeight x ≤ k)
    (htop : (2 : ℝ) ^ ((k : ℝ) - D) ≤ ((affineFinset A ∩ topLayer N k).card : ℝ)) :
    ∃ (n : ℕ) (L : Cube n →ₗ[ZMod 2] Cube N) (I : Finset (Fin n)),
      (k : ℝ) - D ≤ (n : ℝ) ∧ n ≤ k ∧ Function.Injective L ∧ LinearMap.range L = A.2 ∧
      (k : ℝ) - 1300 * D ≤ (I.card : ℝ) ∧ DuplicatePairs L I := by sorry

/-- **Lemma 5.** The positivity obstruction for subspaces with many duplicated bits. -/
theorem lemma5 {N k n : ℕ} {f : Cube N → ℝ} {A : AffineSubspaceF2 N} {c : ℝ}
    (hpd : IsPosDef f) (hball : SupportedOnBall k f)
    (hconst : ∀ x : Cube N, memAffine A x → f x = c) (hc : 1 ≤ |c|)
    (L : Cube n →ₗ[ZMod 2] Cube N) (hL : LinearMap.range L = A.2) (I : Finset (Fin n))
    (hdup : DuplicatePairs L I) (hk : 16 ≤ k) (hM_lo : 3 * k ≤ 4 * I.card)
    (hM_hi : I.card ≤ k) :
    1 ≤ 2 * f 0 * Real.exp (-(Real.sqrt (k : ℝ)) / 8) := by sorry

end PaperForms

/-! ## Finite steps -/

namespace SmallExact

/-- Supporting step for Theorem 7: the ten-edge construction of Bernshteyn and Kostochka. -/
theorem bk10_canAntipodalCover : CanAntipodalCover 4 10 := by sorry

/-- Supporting step for Theorem 7: the matrix identity forced by nine edges at `k = 4` has no solution.
The hypotheses are meant to be contradictory. -/
theorem three_by_three_impossibility (C : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (hdiagC : ∀ a : Fin 3, C a a = 0)
    (hd : ∀ i : Fin 3, d i = 1 ∨ d i = -1)
    (heq : V3 * C * V3ᵀ + W3 * Matrix.diagonal d * W3ᵀ = 0) : False := by sorry

/-- Supporting step for Theorem 7: a bound over partitions of `k` into positive even parts. -/
theorem even_k_ge_six_prod_lt {k : ℕ} (heven : Even k) (hk : 6 ≤ k)
    (parts : List ℕ) (hparts : ∀ a ∈ parts, Even a ∧ 0 < a) (hsum : parts.sum = k) :
    (parts.map (· + 1)).prod < 2 ^ (k - 1) + 1 := by sorry

/-- Supporting step for Corollary 8: an unsatisfiable 2-CNF with six clauses. -/
theorem cnf6_canUnaryCover : CanUnaryCover 2 6 := by sorry

end SmallExact

/-! ## The external theorem and the conditional forms -/

namespace Unconditional

/-- The hypothesis `PFRChar2` holds. The proof translates `PFR_conjecture` from the published
formalization `teorth/pfr` and claims nothing new. -/
theorem pfrChar2 : PFRChar2 := by sorry

end Unconditional

namespace Headline

/-- Conditional form of `Unconditional.mTilde2_cubic_gap`, proved without the PFR library. -/
theorem mTilde2_cubic_gap (hPFR : PFRChar2) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 4 ≤ k → Even k →
      (2 : ℝ) ^ (k - 1) + max 2 (c * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ (mTilde2 k : ℝ) := by sorry

/-- Conditional form of `Unconditional.mTilde2Prime_cubic_gap`. -/
theorem mTilde2Prime_cubic_gap (hPFR : PFRChar2) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
      (2 : ℝ) ^ k + max 2 (c * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ (mTilde2Prime k : ℝ) := by sorry

end Headline

namespace MainTheorems

/-- Conditional form of `Unconditional.theorem1_dp_cubic_gap`. -/
theorem theorem1_dp_cubic_gap (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m : ℕ}, 2 ≤ k → Even k → CanAntipodalCover k m →
      2 ^ (k - 1) < m ∧ (k : ℝ) ≤ C * ((m - 2 ^ (k - 1) : ℕ) : ℝ) ^ 3 := by sorry

/-- Conditional form of `Unconditional.theorem2_fourier_cubic_gap`. -/
theorem theorem2_fourier_cubic_gap (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N k s : ℕ} (hs : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → IsPosDef f → SupportedOnBall k f →
      f 0 = (s : ℝ) →
      2 ^ (k - 1) ≤ (topSupport k f).card →
      (k : ℝ) ≤ C * (s : ℝ) ^ 3 := by sorry

/-- Conditional form of `Unconditional.corollary8_cnf_cubic_gap`. -/
theorem corollary8_cnf_cubic_gap (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m : ℕ}, 2 ≤ k → CanUnaryCover k m →
      2 ^ k + 2 ≤ m ∧ (k : ℝ) ≤ C * ((m - 2 ^ k : ℕ) : ℝ) ^ 3 := by sorry

end MainTheorems

namespace PaperForms

/-- Conditional form of `Unconditional.proposition_3_1`. -/
theorem proposition_3_1 (hPFR : PFRChar2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N s : ℕ} (_ : 1 ≤ s) (f : Cube N → ℝ),
      IsIntValued f → spectralNorm f ≤ (s : ℝ) →
      ∃ (ℓ : ℕ) (H : Fin ℓ → Submodule (ZMod 2) (Cube N))
        (z : ∀ i, (Cube N ⧸ H i) → ℤ),
        ℓ ≤ 2 * s ∧
        (∀ x, f x = ∑ i, (z i ((H i).mkQ x) : ℝ)) ∧
        (∀ i, 1 ≤ {c | z i c ≠ 0}.ncard) ∧
        ∑ i, Real.log (2 * ({c | z i c ≠ 0}.ncard : ℝ)) ≤ C * (s : ℝ) ^ 3 := by sorry

end PaperForms

end BinaryDPGap
