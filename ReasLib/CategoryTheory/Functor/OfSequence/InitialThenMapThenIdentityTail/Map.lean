/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.OfSequence.InitialThenMapThenIdentityTail.Basic

/-!
# Maps of Stabilizing Sequential Diagrams

This leaf packages the natural transformation of diagrams
`⊥ ⟶ X ⟶ Y ⟶ Y ⟶ ⋯` induced by a commutative square `u ≫ g = f ≫ v`.
The basic construction and its colimit interface are in `Basic`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Functor.InitialThenMapThenIdentityTail

variable {C : Type u} [Category.{v} C] [HasInitial C]

noncomputable section

/-- The stagewise components induced by a commutative square of input morphisms. -/
def component {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ∀ n : ℕ, stage X Y n ⟶ stage X' Y' n
  | 0 => 𝟙 _
  | 1 => f
  | _ + 2 => g

end

end CategoryTheory.Functor.InitialThenMapThenIdentityTail
