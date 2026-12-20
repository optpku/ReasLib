/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.InvariantSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommInvariants
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections

/-!
# Global sections and germs of étale module sheaves

For a connected scheme and a finite coefficient ring, `sections` evaluates a module
sheaf on the identity object of the small étale site. A geometric point gives a
pointing of this object, and `sectionGerm` sends a global section to its germ in
the stalk at that point.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace NoncommAssociatedSections
open AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
variable {X : Scheme.{u}} (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [ConnectedSpace X] (xbar : GeometricPoint X)
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- Global sections are evaluation on the identity object of the small étale site. -/
def sections : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤ ModuleCat.{u + 1} Λ :=
  sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation X.Etaleᵒᵖ (ModuleCat.{u + 1} Λ)).obj (op (AlgebraicGeometry.Scheme.Etale.globalEtale X))

/-- The geometric point regarded as a pointing of the identity étale object. -/
def globalPoint : (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).fiber.obj (AlgebraicGeometry.Scheme.Etale.globalEtale X) :=
  Over.homMk xbar.hom

/-- The section-to-stalk morphism is the actual germ map at the geometric point. -/
def sectionGerm (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (sections Λ).obj F ⟶ (StalkRepresentation.stalk Λ xbar).obj F :=
  (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber (AlgebraicGeometry.Scheme.Etale.globalEtale X) (globalPoint xbar) F.obj

end NoncommAssociatedSections
