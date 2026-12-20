/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactificationChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.GeometricCohomology
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior

/-!
# Base change of a compactification's open immersion

For a scheme over a field with a chosen compactification, this module defines the
map from the geometric base change of the scheme to that of its compactification.
It is the map between the two pullbacks over the algebraic closure induced by the
original open immersion. This is the open immersion used for extension by zero
in geometric compactly supported étale cohomology.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace ActualGeometricCompactSupport
variable {k : Type u} [Field k]
variable (X : SchemeOverField k) (P : Compactification.Of (Spec (CommRingCat.of k)) X)

/-- The geometric open immersion is the actual map between the two base-change pullbacks. -/
def interior : geometricBaseChange X ⟶ geometricBaseChange P.obj.right :=
  pullback.map X.hom (FieldExtension.specMap k (AlgebraicClosure k))
    P.obj.right.hom (FieldExtension.specMap k (AlgebraicClosure k))
    (Compactification.Of.ι P) (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id, Compactification.Of.ι] using P.obj.hom.w.symm) (by simp)

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]

variable [HasSheafify (geometricBaseChange P.obj.right).smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf (geometricBaseChange P.obj.right).smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [(geometricBaseChange P.obj.right).smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]

end ActualGeometricCompactSupport
