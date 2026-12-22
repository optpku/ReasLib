/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Spectrum.Prime.Module
import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support

/-!
# Removing embedded associated points by a quotient

This file records coherent subobjects whose support is nowhere dense relative
to the support of an ambient module and the resulting quotient properties.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open Set TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (F : X.Modules)

/-- A coherent subobject whose support is nowhere dense inside the support of
the ambient module. -/
def IsCoherentNowhereDenseSubobject (K : Subobject F) : Prop :=
  ((K : X.Modules)).IsCoherent ∧
    IsNowhereDense
      (Subtype.val ⁻¹' moduleSupport ((K : X.Modules)) : Set (moduleSupport F))

/-- A subobject is coherent and nowhere dense exactly when its underlying
module is coherent and its support is nowhere dense in the ambient support. -/
theorem isCoherentNowhereDenseSubobject_iff (K : Subobject F) :
    F.IsCoherentNowhereDenseSubobject K ↔
      ((K : X.Modules)).IsCoherent ∧
        IsNowhereDense
          (Subtype.val ⁻¹' moduleSupport ((K : X.Modules)) : Set (moduleSupport F)) :=
  Iff.rfl

/-- The underlying module of a coherent nowhere-dense subobject is coherent. -/
theorem IsCoherentNowhereDenseSubobject.isCoherent {K : Subobject F}
    (hK : F.IsCoherentNowhereDenseSubobject K) :
    ((K : X.Modules)).IsCoherent :=
  hK.1

/-- The support of a coherent nowhere-dense subobject is nowhere dense in the
support of the ambient module. -/
theorem IsCoherentNowhereDenseSubobject.isNowhereDense {K : Subobject F}
    (hK : F.IsCoherentNowhereDenseSubobject K) :
    IsNowhereDense
      (Subtype.val ⁻¹' moduleSupport ((K : X.Modules)) : Set (moduleSupport F)) :=
  hK.2

variable [IsLocallyNoetherian X] [F.IsCoherent]

end AlgebraicGeometry.Scheme.Modules
