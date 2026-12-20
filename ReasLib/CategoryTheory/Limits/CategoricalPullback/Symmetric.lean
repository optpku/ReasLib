/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Symmetric presentation of a categorical pullback

Comparison between the ordinary iso-comma model `F ⊡ G` and the symmetric diagonal model
`(F.prod G) ⊡ Functor.diag C`.
-/

@[expose] public section

namespace CategoryTheory.Limits

open CategoryTheory.Prod
open CategoricalPullback
open CategoricalPullback.CatCommSqOver
open scoped CategoricalPullback

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

noncomputable section

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]

/- `CategoricalPullback` is the verified owner for both presentations: applied to `F.prod G`
and `Functor.diag C` it gives exactly the quintuple category, while applied to `F` and `G` it
gives the triple category from Example 4.31.3. `CategoricalPullback.functorEquiv` and
`CatCommSqOver.toFunctorToCategoricalPullback` construct the comparison from a square, but
mathlib has no equivalence theorem for this diagonal specialization. The square conversion is
therefore generalized only over its apex and input square; specializing it to the canonical
diagonal pullback square recovers the source functor and gives later items a reusable bridge. -/

/- Operations converting symmetric diagonal squares to ordinary pair squares. -/
namespace CategoricalPullback.CatCommSqOver.Symmetric

/-- Project a square over `F.prod G` and `Functor.diag C` to a square over `F` and `G`.
Objectwise, the two components of the structural isomorphism are combined as `a ≪≫ b.symm`. -/
def toPair (F : A ⥤ C) (G : B ⥤ C)
    {X : Type u₄} [Category.{v₄} X]
    (P : CatCommSqOver (F.prod G) (Functor.diag C) X) :
    CatCommSqOver F G X where
  fst := P.fst ⋙ CategoryTheory.Prod.fst A B
  snd := P.fst ⋙ CategoryTheory.Prod.snd A B
  iso :=
    (Functor.isoWhiskerRight P.iso (CategoryTheory.Prod.fst C C) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft P.snd (Functor.prod'CompFst (𝟭 C) (𝟭 C)) ≪≫
      Functor.rightUnitor _) ≪≫
    (Functor.isoWhiskerRight P.iso (CategoryTheory.Prod.snd C C) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft P.snd (Functor.prod'CompSnd (𝟭 C) (𝟭 C)) ≪≫
      Functor.rightUnitor _).symm

namespace toPair

end toPair

end CategoricalPullback.CatCommSqOver.Symmetric

/- Symmetries between the ordinary and diagonal presentations of categorical pullbacks. -/
namespace CategoricalPullback.Symmetric

/-- The canonical comparison from the symmetric quintuple model
`(F.prod G) ⊡ (Functor.diag C)` to the triple model `F ⊡ G`. On objects it sends
`(A, B, C, a, b)` to `(A, B, a ≪≫ b.symm)`, i.e. to `(A, B, b⁻¹ ∘ a)`. -/
def comparison (F : A ⥤ C) (G : B ⥤ C) :
    (F.prod G) ⊡ (Functor.diag C) ⥤ F ⊡ G :=
  (toFunctorToCategoricalPullback F G _).obj
    (CatCommSqOver.Symmetric.toPair F G
      ((toCatCommSqOver (F.prod G) (Functor.diag C) _).obj (𝟭 _)))

namespace comparison

end comparison

end CategoricalPullback.Symmetric

end

end CategoryTheory.Limits
