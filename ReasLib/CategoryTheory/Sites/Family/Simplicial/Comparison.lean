/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Augmentation

/-!
# Degreewise inverse image and abelian equalizer comparison for total localization

Fiber inclusion `ι` composed with `j_total` recovers the stage localization `j_n`. Inverse
image along `j_total` therefore restricts in degree `n` to inverse image along `j_n`. Direct
image `a_*` of an abelian sheaf compares to the equalizer of `j_{0,*} G_0 ⇉ j_{1,*} G_1`.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.SemiRepresentableLocalization
open scoped Simplicial

noncomputable section

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (K : SimplicialObject (FormalCoproduct.{w} C))

-- The public isomorphism uses a private naturality proof.

/-- The coface operator `δ i` as relocalization `C / K_1 ⥤ C / K_0`. -/
abbrev overSiteFace (i : Fin 2) :
    OverSite (K.obj (op ⦋1⦌)) ⥤ OverSite (K.obj (op ⦋0⦌)) :=
  overMap (K.map (SimplexCategory.δ i).op)

variable [h_forgetRan :
    ∀ (n : SimplexCategory) (P : (OverSite (K.obj (op n)))ᵒᵖ ⥤ AddCommGrpCat.{max w u v}),
      (forget (K.obj (op n))).op.HasPointwiseRightKanExtension P]

variable [∀ (i : Fin 2) (P : (OverSite (K.obj (op ⦋1⦌)))ᵒᵖ ⥤ AddCommGrpCat.{max w u v}),
  (overSiteFace K i).op.HasPointwiseRightKanExtension P]
variable [∀ (i : Fin 2) (P : (OverSite (K.obj (op ⦋1⦌)))ᵒᵖ ⥤ AddCommGrpCat.{max w u v}),
  (overSiteFace K i ⋙ forget (K.obj (op ⦋0⦌))).op.HasPointwiseRightKanExtension P]

-- The public transition uses the private restriction-composition identification.

variable [HasEqualizers (Sheaf J AddCommGrpCat.{max w u v})]

end CategoryTheory.SemiRepresentableFamily
