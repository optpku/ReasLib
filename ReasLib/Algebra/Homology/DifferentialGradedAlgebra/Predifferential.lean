/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Hom
public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Derivation
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra

/-!
# Chain differential graded algebras as graded algebras with a predifferential

This file is the canonical bridge from the existing chain-DGA presentation to
the reusable chain-graded algebra, predifferential, and graded-homomorphism API.
-/

@[expose] public section

universe u v

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace ChainDGAlgebra

/-- The chain-graded algebra underlying a chain differential graded algebra. -/
@[stacks 09PR "infrastructure: the chain-graded algebra underlying a chain DGA"]
def toChainGradedAlgebra (A : ChainDGAlgebra.{u, v} R) : ChainGradedAlgebra.{u, v} R where
  X := A.X
  mul := A.mul
  one := A.one
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := A.mul_one

/-- The explicit degree-`-1` homogeneous map family underlying the DGA differential. -/
def predifferentialMap (A : ChainDGAlgebra.{u, v} R) :
    ChainGradedAlgebra.HomogeneousMap A.toChainGradedAlgebra (-1) :=
  fun i ↦ (A.d i).hom

end ChainDGAlgebra

namespace ChainDGAlgebra.Hom

variable {A B C : ChainDGAlgebra.{u, v} R}

end ChainDGAlgebra.Hom

namespace ChainDGAlgebra

end ChainDGAlgebra
