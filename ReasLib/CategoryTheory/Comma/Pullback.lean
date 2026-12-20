/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Logic.Equiv.Defs

/-!
# Comma morphisms as maps in over categories

For a functor `G : B ⥤ C`, an object of `Comma (𝟭 C) G` is an arrow in `C`
with codomain `G.obj b` for some object `b` of `B`. A comma morphism determines a
base map in `B` and a morphism in the over category of the target base's image under
`G`. The source arrow is viewed in that over category by postcomposing with the
image of the base map.

`toSigmaOverMap` constructs this pair, and `fromSigmaOverMap` reconstructs the
comma morphism from it.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Comma

variable {B : Type u₁} {C : Type u₂} [Category.{v₁} B] [Category.{v₂} C]
variable (G : B ⥤ C) (source target : Comma (𝟭 C) G)

/-- A comma morphism determines its base map and a morphism over the target base. -/
def toSigmaOverMap (φ : source ⟶ target) :
    Σ g : source.right ⟶ target.right,
      (Over.map (G.map g)).obj (Over.mk source.hom) ⟶ Over.mk target.hom :=
  ⟨φ.right, Over.homMk φ.left φ.w⟩

/-- A base map and a morphism over the target base determine a comma morphism. -/
def fromSigmaOverMap
    (σ : Σ g : source.right ⟶ target.right,
      (Over.map (G.map g)).obj (Over.mk source.hom) ⟶ Over.mk target.hom) :
    source ⟶ target where
  left := σ.2.left
  right := σ.1
  w := Over.w σ.2

variable [Limits.HasPullbacks C]

end CategoryTheory.Comma
