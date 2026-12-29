module

public import BinaryDPGap.Definitions
public import BinaryDPGap.SmallExact
public import BinaryDPGap.FourierReduction
public import BinaryDPGap.RigidityAndPositivity
public import BinaryDPGap.IdempotentDecomp
public import BinaryDPGap.MainTheorems
public import BinaryDPGap.Headline
public import BinaryDPGap.PaperForms

/-!
# BinaryDPGap — root module

Formalization of *The gap above the first-moment bound for binary DP-colouring*.

* `MainTheorems`: Theorems 1, 2, 6, 7 and Corollary 8 for an arbitrary number `m` of edges.
* `PaperForms`: Proposition 3.1 and Lemmas 4 and 5 exactly as the paper states them.
* `Headline`: the same bounds for the minima `mTilde2 k` and `mTilde2Prime k`, and the
  equivalence between general DP-constraints and antipodal pairs.

Theorems 1 and 2 and the cubic part of Corollary 8 take the polynomial Freiman–Ruzsa theorem as
the explicit hypothesis `PFRChar2`. The library `BinaryDPGapPFR` proves that hypothesis from
`teorth/pfr` and restates them without it. Everything else is unconditional.

`Audit.lean` prints the axioms of every headline theorem.
-/
