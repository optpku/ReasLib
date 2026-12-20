/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Grothendieck.SimplicialTopos

/-!
# Morphisms of fiberwise simplicial sites

A natural transformation with cocontinuous component functors induces
stagewise morphisms of topoi. Its naturality squares induce canonical
comparisons between their composites with the simplex structure maps.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace CategoryTheory.Grothendieck

variable {F F' : SimplicialObject Cat.{v, u}}
variable (J : ∀ n, Precoverage (F.obj n)) (J' : ∀ n, Precoverage (F'.obj n))
variable [instF : IsFiberwiseSite F J] [instF' : IsFiberwiseSite F' J']
include instF instF'

/-- A morphism of fiberwise simplicial sites: a natural
transformation `α : F ⟶ F'` whose component functors
`(α.app n).toFunctor : F.obj n ⥤ F'.obj n` are cocontinuous. Each component induces a
morphism of topoi `h_n : Sh(F.obj n) ⟶ Sh(F'.obj n)`. Property `P` is not required of
these components. -/
class IsFiberwiseMorphism (α : F ⟶ F') : Prop where
  /-- Each component functor is cocontinuous for the fiber topologies. -/
  isCocontinuous : ∀ n, ((α.app n).toFunctor).IsCocontinuous
    (J n).toGrothendieck (J' n).toGrothendieck

variable (α : F ⟶ F')
variable [hα : IsFiberwiseMorphism J J' α]
include hα

/-- Every component of a fiberwise morphism of simplicial sites is cocontinuous. -/
instance IsFiberwiseMorphism.instIsCocontinuous (n : SimplexCategoryᵒᵖ) :
    ((α.app n).toFunctor).IsCocontinuous (J n).toGrothendieck (J' n).toGrothendieck :=
  hα.isCocontinuous n

variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasSheafify (J' n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F'.obj (op n))ᵒᵖ ⥤ Type w),
    ((F'.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ n (P : (F.obj n)ᵒᵖ ⥤ Type w),
    ((α.app n).toFunctor).op.HasPointwiseRightKanExtension P]

variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor ⋙ (α.app (op m)).toFunctor).op.HasPointwiseRightKanExtension P]

end CategoryTheory.Grothendieck

