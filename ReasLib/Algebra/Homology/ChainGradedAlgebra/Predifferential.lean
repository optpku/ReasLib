/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Derivation

/-!
# Predifferentials on chain-graded algebras

A predifferential is a degree-`-1` graded derivation without a square-zero
assumption.  Its square is constructed explicitly as a degree-`-2` derivation,
and square-zero and graded-closed conditions are exposed as separate predicates.
-/

@[expose] public section

universe u v

variable {R : Type u} [CommRing R]

namespace ChainGradedAlgebra

variable (A : ChainGradedAlgebra.{u, v} R)

namespace Predifferential

variable {A : ChainGradedAlgebra.{u, v} R}

end Predifferential

namespace Derivation

variable {A : ChainGradedAlgebra.{u, v} R} {k : ℤ}

end Derivation

namespace Predifferential

variable {A : ChainGradedAlgebra.{u, v} R}

end Predifferential

end ChainGradedAlgebra
