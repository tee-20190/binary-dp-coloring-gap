module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Mathlib imports

The Mathlib modules that the proofs actually use (computed from the compiled proof terms).
Importing all of `Mathlib` works for this package alone, but clashes with `teorth/pfr`, which
redefines `ProbabilityTheory.IdentDistrib.prodMk`; the library `BinaryDPGapPFR` needs both.
-/
