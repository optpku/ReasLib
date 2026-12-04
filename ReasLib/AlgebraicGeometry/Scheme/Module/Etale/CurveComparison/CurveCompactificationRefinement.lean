/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactificationChange
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Compactification

/-!
# Fixed-interior refinements of curve compactifications

This module re-exports refinements of compactifications with a fixed open
interior, the compactification results for curves over a field, and the
change-of-compactification interface for compactly supported étale cohomology.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualCurveRefinement
variable {k : Type u} [Field k]
variable (U C : SchemeOverField k) [Curve U] [Curve C]
variable [hregular : Scheme.Regular C.left] 
variable (j : U ⟶ C) [hopen : IsOpenImmersion j.left]
variable (P : Compactification.Of (Spec (CommRingCat.of k)) U)

variable [HasSheafify P.obj.right.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify C.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf P.obj.right.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf C.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ F : U.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
    (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]
variable [∀ F : U.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
    (etaleRestriction j.left).op.HasLeftKanExtension F]

end ActualCurveRefinement
