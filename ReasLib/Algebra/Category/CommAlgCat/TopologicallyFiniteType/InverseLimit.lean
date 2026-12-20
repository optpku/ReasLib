/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import ReasLib.Algebra.Category.CommAlgCat.Module
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic
public import ReasLib.RingTheory.AdicCompletion.InverseSystem
public import ReasLib.Algebra.Category.CommAlgCat.AdicQuotient
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType

/-!
# Inverse limits of finite-type adic algebra systems

The inverse-limit functor sending a finite-type adic inverse system
`(B n)` to `lim B n`, together with explicit unit and counit comparison maps
against `toAdicSystem`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PNatInverseSystem
noncomputable section

universe u

namespace AdicAlgebraSystem

variable {A : Type u} [CommRing A]

/-- The `A`-algebra structure on an arbitrary stage of an inverse system over
`quotientSystem I`, obtained from `instAlgebra` at `OrderDual.ofDual i`. -/
instance instAlgebraObj (I : Ideal A) (B : Under (quotientSystem I))
    (i : OrderDual ℕ+) :
    Algebra A (B.right.obj i) :=
  instAlgebra I B (OrderDual.ofDual i)

/-- Completeness along `I` implies completeness along the extended ideal
`I B`. -/
instance instIsAdicComplete_map (I : Ideal A) (B : Type u) [CommRing B]
    [Algebra A B] [IsAdicComplete I B] :
    IsAdicComplete (I.map (algebraMap A B)) B :=
  (IsAdicComplete.map_algebraMap_iff I B).mpr inferInstance

end AdicAlgebraSystem
