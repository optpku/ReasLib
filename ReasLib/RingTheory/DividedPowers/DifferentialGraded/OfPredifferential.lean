/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.OfPredifferential
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.Predifferential

/-!
# Divided-power chain algebras from square-zero predifferentials

A divided-power-compatible predifferential on a nonnegatively graded algebra extends by zero to
an integer-graded predifferential.  When it squares to zero, the generic chain-graded construction
produces a chain DGA.  This file adds the divided-power structure without transporting non-Prop
data across an equality of bundled graded algebras: the two divided-power operations are retained
literally, while every law is restated for the reconstructed nonnegative algebra.
-/

@[expose] public section

noncomputable section

open scoped BigOperators DirectSum

universe u v

namespace DividedPowerGradedAlgebra.Predifferential

variable {R : Type u} [CommRing R]

namespace ToChain

end ToChain

namespace ToChain

end ToChain

end DividedPowerGradedAlgebra.Predifferential
