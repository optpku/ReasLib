/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactificationChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NormalizedKummerTrace

/-!
# Imports for normalized trace under compactification change

This module re-exports étale inverse image along a change of compactification
and the normalized Kummer trace interface. The trace setup uses roots of
unity of positive order invertible in the base field, with extension by
zero from the open curve.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.AssociatedModule
noncomputable section
universe u

namespace ActualNormalizedTraceTransport
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (C D : SchemeOverField k)
variable [Curve C] [Smooth C.hom] 
variable [Curve D] [Smooth D.hom] 
variable [HasSheafify C.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify D.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf C.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf D.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable (n : ℕ) (hpos : 0 < n) (hn : IsUnit (n : k))

variable {U : Scheme.{u}} [hnonempty : Nonempty U]
variable (j : U ⟶ C.left) (j' : U ⟶ D.left) (f : D.left ⟶ C.left)
variable [IsOpenImmersion j] [IsOpenImmersion j'] [hproper : IsProper f]
variable (hcart : IsPullback (𝟙 U) j' j f)
variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j').op.HasLeftKanExtension F]
variable [∀ F : C.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (smallEtalePullback f).op.HasLeftKanExtension F]

end ActualNormalizedTraceTransport
