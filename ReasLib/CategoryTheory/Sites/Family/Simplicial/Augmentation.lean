/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.CategoryTheory.Sites.Family.Localization
public import ReasLib.CategoryTheory.Sites.Grothendieck.SimplicialTopos
public import ReasLib.CategoryTheory.Sites.Localization.SemiRepresentable
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmentation

/-!
# Localization functors of a simplicial semi-representable object

The obvious forgetful functor `j_total` on `(C / K)_total` is assembled from the
stage localizations `forget (K.obj n)`. The augmentation presenting functors
`u_n = j_0 ∘ u_φ` and `U ↦ u_n(U)` are compared to `j_n` and `j_total` by the
relocalization-forgetful isomorphism `overMap_forget`.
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

/-- The common composite `u_n = j_0 ∘ u_φ` along the constant operator `⦋0⦌ ⟶ n`. -/
def stageForget (n : SimplexCategory) : OverSite (K.obj (op n)) ⥤ C :=
  overMap (K.map (SimplexCategory.const ⦋0⦌ n 0).op) ⋙ forget (K.obj (op ⦋0⦌))

section StageTopos

variable [∀ (n : SimplexCategory) (P : (OverSite (K.obj (op n)))ᵒᵖ ⥤ Type (max w u v)),
  (stageForget K n).op.HasPointwiseRightKanExtension P]

variable [∀ (n : SimplexCategoryᵒᵖ) (P : (OverSite (K.obj n))ᵒᵖ ⥤ Type (max w u v)),
  (forget (K.obj n)).op.HasPointwiseRightKanExtension P]

end StageTopos

section TotalTopos

section

end

end TotalTopos

end CategoryTheory.SemiRepresentableFamily
