/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.AffineRestriction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward

/-!
# Section maps for affine base change

For a morphism `b : Y ⟶ X` and opens `U` of `X` and `V` of `Y` with
`V ≤ preimage b U`, `ActualSchemeSections.ringMap` pulls back sections of the
structure sheaf on `U` and restricts them to `V`. The module also provides the
additive pushforward of module sheaves along `b`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u

namespace ActualSchemeSections

open ActualAffineRestriction

variable {X Y : Scheme.{u}} (b : Y ⟶ X)

abbrev preimage (U : X.Opens) : Y.Opens := RingedSpace.preimageOpen b.toShHom U

def ringMap {U : X.Opens} {V : Y.Opens} (h : V ≤ preimage b U) : Γ(X, U) →+* Γ(Y, V) :=
  (Y.toRingedSpace.restrictionRingHom h).comp
    (RingedSpace.sectionsMapOnOpen b.toShHom U).hom

abbrev push : Y.Modules ⥤ X.Modules := RingedSpace.Hom.pushforward b.toShHom

instance push_additive : (push b).Additive :=
  inferInstanceAs (Scheme.Modules.pushforward b).Additive

-- Local instance justification (defeq pin): align the scheme presentation with the canonical localization used by the right-derived comparison.
local instance : (DerivedCategory.Q : CochainComplex Y.Modules ℤ ⥤ DerivedCategory Y.Modules).IsLocalization
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp

end ActualSchemeSections
