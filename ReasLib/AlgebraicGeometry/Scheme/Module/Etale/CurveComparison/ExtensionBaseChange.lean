/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactificationChange

/-!
# Base-change inputs for extension by zero

This module re-exports the change-of-compactification interface for étale
cohomology with compact support. Its local setup is a Cartesian square of
open immersions, with sheafification and left Kan extensions for extension
by zero and pullback on the small étale sites.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u v w

namespace ActualExtensionBaseChange
variable {U U' C D : Scheme.{u}}
variable (j : U ⟶ C) (j' : U' ⟶ D) (g : U' ⟶ U) (f : D ⟶ C)
variable [IsOpenImmersion j] [IsOpenImmersion j']
variable (hcart : IsPullback g j' j f)

variable (A : Type v) [Category.{w} A]

variable [HasWeakSheafify C.smallEtaleTopology A]
variable [HasWeakSheafify D.smallEtaleTopology A]
variable [HasWeakSheafify U'.smallEtaleTopology A]
variable [∀ F : U.Etaleᵒᵖ ⥤ A, (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : U'.Etaleᵒᵖ ⥤ A, (etaleRestriction j').op.HasLeftKanExtension F]
variable [∀ F : C.Etaleᵒᵖ ⥤ A, (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ F : U.Etaleᵒᵖ ⥤ A, (smallEtalePullback g).op.HasLeftKanExtension F]

end ActualExtensionBaseChange
