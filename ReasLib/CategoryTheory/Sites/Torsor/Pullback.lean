/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.CategoryTheory.Sites.Torsor.IsoClasses

/-!
# Inverse image of torsors on sites

The inverse image of a torsor is obtained by transporting its sheaf action
through the product and coefficient comparisons for sheaf inverse image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

variable (K)
variable (f : C ⥤ D) [f.IsContinuous J K]
variable [∀ P : Cᵒᵖ ⥤ Type w, f.op.HasLeftKanExtension P]
variable [∀ P : Cᵒᵖ ⥤ GrpCat.{w}, f.op.HasLeftKanExtension P]
variable [HasWeakSheafify K (Type w)] [HasWeakSheafify K GrpCat.{w}]
variable [J.HasSheafCompose (CategoryTheory.forget GrpCat.{w})]
variable [K.HasSheafCompose (CategoryTheory.forget GrpCat.{w})]
variable [(CategoryTheory.forget GrpCat.{w}).PreservesLeftKanExtensions f.op]
variable [K.PreservesSheafification (CategoryTheory.forget GrpCat.{w})]
variable [hLeftExact : PreservesFiniteLimits (f.sheafPullback (Type w) J K)]

set_option backward.privateInPublic true in
private def prodSection (A B : Sheaf K (Type w)) {U : Dᵒᵖ}
    (a : A.obj.obj U) (b : B.obj.obj U) : (A ⨯ B).obj.obj U :=
  (PreservesLimitPair.iso (sheafToPresheaf K (Type w)) A B).inv.app U
    (FunctorToTypes.prodMk a b)

-- Exposing scalar multiplication requires access to its private product-section formula.

end CategoryTheory.Sheaf.Torsor
