/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenImmersion.BasicOpen
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.RingTheory.QuasiFinite.FiniteType
public import ReasLib.Algebra.Module.LocalizedModule.Away.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Equiv
public import ReasLib.LinearAlgebra.TensorProduct.Bimodule.Associator
public import ReasLib.RingTheory.Localization.Away.Relative
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Localization of a finite model over the base

For a tower of commutative algebras `A → B' → B` and an element `f : A`,
`Algebra.RelativeDualizingModule.awayFactorMap` factors the map from `B'`
to `B` through the localization of `B'` at the image of `f`. A compatible
algebra structure over `Localization.Away f` makes that image a unit in
`B`, so the factorization follows from the universal property of localization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct TensorProduct.Right

universe u v

namespace Algebra.RelativeDualizingModule

variable (A : Type u) (B' B : Type v)
variable [CommRing A] [CommRing B'] [CommRing B]
variable [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]

/-- The canonical map from the localization of the finite model `B'` to a target `B` in which
`f : A` is invertible. -/
noncomputable def awayFactorMap (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B] :
    Localization.Away (algebraMap A B' f) →+* B :=
  IsLocalization.Away.lift (algebraMap A B' f)
    (Eq.mp
      (congrArg IsUnit
        ((IsScalarTower.algebraMap_apply A (Localization.Away f) B f).symm.trans
          (IsScalarTower.algebraMap_apply A B' B f)))
      ((IsLocalization.Away.algebraMap_isUnit f).map
        (algebraMap (Localization.Away f) B)))

end Algebra.RelativeDualizingModule
