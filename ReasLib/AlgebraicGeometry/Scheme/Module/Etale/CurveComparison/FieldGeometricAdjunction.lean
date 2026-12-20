/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldModuleDescent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricSource
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction

/-!
# Étale direct image to the spectrum of a field

For a quasi-compact, quasi-separated scheme over a field, `directImage` is the
pushforward of module sheaves along the structure morphism on small étale
sites. The functor defining this pushforward sends an étale object over the
field to its base change to the scheme, denoted by `pulledObject`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
noncomputable section
universe u

namespace FieldGeometricAdjunction
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
    (smallEtalePullback f).op.HasLeftKanExtension F]
variable (X : SchemeOverField k) [CompactSpace X.left] [QuasiSeparatedSpace X.left]

/-- The actual arithmetic direct image to the field's etale site. -/
def directImage := (smallEtalePullback X.hom).sheafPushforwardContinuous
  (ModuleCat.{u + 1} R) (Spec (.of k)).smallEtaleTopology X.left.smallEtaleTopology

/-- The actual etale object over X obtained from a field-etale neighborhood. -/
abbrev pulledObject (U : (Spec (.of k)).Etale) := (smallEtalePullback X.hom).obj U

end FieldGeometricAdjunction
