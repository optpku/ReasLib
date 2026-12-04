/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ExtensionBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NormalizedTraceTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsModuleSheaf

/-!
# Roots of unity and compactly supported trace under pullback

This module re-exports small étale base change for extension by zero along open
immersions, the sheaf of roots of unity, and transport of the normalized trace
for smooth curves over an algebraically closed field along isomorphisms of
compactification pairs.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.AssociatedModule
noncomputable section
universe u

namespace ActualCompactRootsPullback
variable {U U' C D : Scheme.{u}}
variable (j : U ⟶ C) (j' : U' ⟶ D) (g : U' ⟶ U) (f : D ⟶ C)
variable [IsOpenImmersion j] [IsOpenImmersion j']
variable (hcart : IsPullback g j' j f)
variable [HasSheafify C.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify D.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify U'.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf C.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf D.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : U'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j').op.HasLeftKanExtension F]
variable [∀ F : C.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (smallEtalePullback g).op.HasLeftKanExtension F]
variable (n : ℕ)

end ActualCompactRootsPullback

namespace ActualNormalizedTraceTransport
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (C D : SchemeOverField k)
variable [Curve C] [Smooth C.hom] 
variable [Curve D] [Smooth D.hom] 
variable {U U' : Scheme.{u}}
variable (j : U ⟶ C.left) (j' : U' ⟶ D.left)
variable [IsOpenImmersion j] [IsOpenImmersion j']
variable (eU : U' ≅ U) (eC : D.left ≅ C.left)
variable (hcart : IsPullback eU.hom j' j eC.hom)
variable [HasSheafify C.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify D.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify U'.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf C.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf D.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : U'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j').op.HasLeftKanExtension F]
variable [∀ F : C.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (smallEtalePullback eC.hom).op.HasLeftKanExtension F]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (smallEtalePullback eU.hom).op.HasLeftKanExtension F]

end ActualNormalizedTraceTransport
