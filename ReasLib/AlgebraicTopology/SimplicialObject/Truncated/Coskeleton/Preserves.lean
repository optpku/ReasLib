/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteConnected
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Adjunction
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Degreewise
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functors commuting with positive coskeletons

A functor preserving finite connected limits preserves the pointwise right Kan extensions along
a positive truncated-simplex inclusion.  This file packages the resulting objectwise and natural
comparison isomorphisms independently of any particular coefficient-category functor.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.SimplicialObject.Truncated.coskeleton.comp

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

namespace matching

end matching

/-- The objectwise comparison between applying a functor after a chosen coskeleton and taking
the chosen coskeleton after applying the functor. -/
@[stacks 08NJ "objectwise functor-coskeleton comparison"]
noncomputable def isoApp
    (G : C ⥤ D) {k : ℕ} (U : SimplicialObject.Truncated C k)
    [U.HasCoskeleton]
    [G.PreservesRightKanExtension U (SimplexCategory.Truncated.inclusion k).op] :
    U.coskeleton ⋙ G ≅ SimplicialObject.Truncated.coskeleton (U ⋙ G) :=
  G.rightKanExtensionCompIsoOfPreserves U
    (SimplexCategory.Truncated.inclusion k).op

namespace isoApp

end isoApp

end CategoryTheory.SimplicialObject.Truncated.coskeleton.comp
