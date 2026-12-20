/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.Henselian.Pair.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integral base change for pair Henselization

This file owns the tensor comparison from the base change of a pair Henselization to the
Henselization of the target pair.

@stack 0DYE
-/

@[expose] public section

open PrimeSpectrum
open scoped PrimeSpectrum TensorProduct

universe u

noncomputable section

-- Local instance justification (instance diamond): select both canonical tensor-factor algebra
-- structures only while expressing henselian-pair base change.
attribute [local instance] Algebra.TensorProduct.leftAlgebra Algebra.TensorProduct.rightAlgebra

namespace RingPairCat

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (I : Ideal A) (J : Ideal B)
variable [henselianPairInclusion.IsRightAdjoint]

/-- The Henselization of `(B, J)` carries the composite `A`-algebra structure. -/
@[stacks 0DYE "composite algebra structure on the target pair Henselization"]
instance pairOfIdeal_henselizationRing_comp_algebra :
    Algebra A (henselizationRing (pairOfIdeal J)) :=
  (RingHom.comp (toHenselization (pairOfIdeal J)) (algebraMap A B)).toAlgebra

/-- The composite `A → B → B^h` is the canonical scalar tower on a pair Henselization. -/
@[stacks 0DYE "scalar tower on the target pair Henselization"]
instance pairOfIdeal_henselizationRing_isScalarTower :
    IsScalarTower A B (henselizationRing (pairOfIdeal J)) :=
  IsScalarTower.of_algebraMap_eq' rfl

end RingPairCat
