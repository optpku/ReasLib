/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Whiskering

/-!
# Interchange maps for two-sided augmented whiskering

The two orders of horizontally composing maps between precomposed and postcomposed augmentations
define canonical morphisms between the corresponding two-sided whiskerings.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SimplicialObject
open CategoryTheory.Functor

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]

namespace SimplicialObject.Augmented

namespace whisker

namespace interchange

namespace leftRight

/-- The degreewise endpoint using the normalized left point and the right simplicial map. -/
@[stacks 0G5R "left/right horizontal-composite component"]
def app {X : SimplicialObject (C ⥤ C)}
    {ε : X ⟶ (SimplicialObject.const (C ⥤ C)).obj (𝟭 C)}
    {F F' : A ⥤ C} {G G' : C ⥤ B}
    (α : postcompose G ε ⟶ postcompose G' ε)
    (β : precompose F ε ⟶ precompose F' ε)
    (Δ : SimplexCategoryᵒᵖ) :
    (whisker F G ε).left.obj Δ ⟶ (whisker F' G' ε).left.obj Δ :=
  precompose.point β ◫ α.left.app Δ

/-- The point component of the left/right interchange endpoint. -/
@[stacks 0G5R "point component of left/right interchange"]
def rightMap {X : SimplicialObject (C ⥤ C)}
    {ε : X ⟶ (SimplicialObject.const (C ⥤ C)).obj (𝟭 C)}
    {F F' : A ⥤ C} {G G' : C ⥤ B}
    (α : postcompose G ε ⟶ postcompose G' ε)
    (β : precompose F ε ⟶ precompose F' ε) :
    (whisker F G ε).right ⟶ (whisker F' G' ε).right :=
  precompose.point β ◫ α.right

end leftRight

namespace leftRight

end leftRight

namespace rightLeft

/-- The degreewise endpoint using the left simplicial map and normalized right point. -/
@[stacks 0G5R "right/left horizontal-composite component"]
def app {X : SimplicialObject (C ⥤ C)}
    {ε : X ⟶ (SimplicialObject.const (C ⥤ C)).obj (𝟭 C)}
    {F F' : A ⥤ C} {G G' : C ⥤ B}
    (α : postcompose G ε ⟶ postcompose G' ε)
    (β : precompose F ε ⟶ precompose F' ε)
    (Δ : SimplexCategoryᵒᵖ) :
    (whisker F G ε).left.obj Δ ⟶ (whisker F' G' ε).left.obj Δ :=
  (Functor.associator F (X.obj Δ) G).inv ≫
    (β.left.app Δ ◫ postcompose.point α) ≫
    (Functor.associator F' (X.obj Δ) G').hom

/-- The point component of the right/left interchange endpoint. -/
@[stacks 0G5R "point component of right/left interchange"]
def rightMap {X : SimplicialObject (C ⥤ C)}
    {ε : X ⟶ (SimplicialObject.const (C ⥤ C)).obj (𝟭 C)}
    {F F' : A ⥤ C} {G G' : C ⥤ B}
    (α : postcompose G ε ⟶ postcompose G' ε)
    (β : precompose F ε ⟶ precompose F' ε) :
    (whisker F G ε).right ⟶ (whisker F' G' ε).right :=
  (Functor.associator F (𝟭 C) G).inv ≫
    (β.right ◫ postcompose.point α) ≫
    (Functor.associator F' (𝟭 C) G').hom

end rightLeft

namespace rightLeft

end rightLeft

end interchange

end whisker

end SimplicialObject.Augmented

end CategoryTheory
