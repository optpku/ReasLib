/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.EtaleRootsPullback
public import ReasLib.AlgebraicGeometry.Scheme.OverField.CurveDegree

/-!
# Étale pullback and the degree of a curve morphism

This module re-exports the setups for étale cohomology of smooth curves,
pullback with roots-of-unity coefficients on the small étale site, and the
degree of a morphism via function fields. They are the inputs for comparing
pullback in degree two with the degree of a dominant morphism of curves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.AssociatedModule

noncomputable section

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X Y : SchemeOverField k}
variable [Curve X] [Curve Y] [Smooth X.hom] [Smooth Y.hom]

variable (π : X ⟶ Y) [IsDominant π.left]
variable (n : ℕ)
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify Y.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf Y.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ F : (Y.left.Etale)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
    (Scheme.smallEtalePullback π.left).op.HasLeftKanExtension F]

end AlgebraicGeometry
