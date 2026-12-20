/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Commutative

/-!
# The category of strictly commutative chain DGAs

This file bundles strict graded commutativity as an object property. Morphisms are exactly the
existing chain-DGA homomorphisms, so constructions independent of divided powers can use this
category without introducing a second morphism owner.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace ChainDGAlgebra

/-- A chain differential graded algebra equipped with strict graded commutativity. -/
@[stacks 09PK "infrastructure: strictly commutative chain differential graded algebras"]
structure Strict (R : Type u) [CommRing R] where
  /-- The underlying chain differential graded algebra. -/
  toChainDGAlgebra : ChainDGAlgebra.{u, v} R
  /-- The underlying chain DGA is strictly graded commutative. -/
  [isStrictlyCommutative : toChainDGAlgebra.IsStrictlyCommutative]

attribute [instance] Strict.isStrictlyCommutative

namespace Strict

variable {R : Type u} [CommRing R]

end Strict

end ChainDGAlgebra

