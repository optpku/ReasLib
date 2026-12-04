/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CohomologicalDimension
public import ReasLib.CategoryTheory.InverseSystem.Preorder
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Étale cohomological dimension and inverse systems

This module brings together étale cohomological dimension, affine morphisms,
and inverse systems indexed by the order dual of a preorder. The transition
maps run from later stages to earlier ones, giving the setting for diagrams
of quasi-compact, quasi-separated schemes with affine transition maps.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {I : Type u} [Preorder I] [h_nonempty : Nonempty I]
variable [h_directed : IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [h_affine : ∀ {i j : I} (hij : i ≤ j),
    IsAffineHom (OrderDualInverseSystem.transitionMap D hij)]
variable [∀ i : I, CompactSpace (D.obj (OrderDual.toDual i))]
variable [∀ i : I, QuasiSeparatedSpace (D.obj (OrderDual.toDual i))]
variable [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasExt.{u} (Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u})]
variable (c : Cone D)
variable [CompactSpace c.pt] [QuasiSeparatedSpace c.pt]
variable [HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{u})]

include h_nonempty h_directed h_affine

end AlgebraicGeometry.Scheme

end
