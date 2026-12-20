/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Endofunctor.Iteration.Positive

/-!
# Cosimplicial maps on positive endofunctor iterates

This leaf owns the iterated point together with the coface and codegeneracy maps obtained from a
point and a multiplication-like natural transformation, including their reusable cosimplicial
identities.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.IteratedEndofunctor

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace IteratedEndofunctor

namespace point

/-- Iterating a point `η : 𝟭 C ⟶ Y` at an object is the canonical coalgebra unfold into each
positive iterate of `Y`. -/
@[stacks 0G5M "component of an iterated endofunctor point"]
def component {Y : C ⥤ C} (η : 𝟭 C ⟶ Y) :
    (n : ℕ) → (X : C) → X ⟶ (Y ⁺⦋n⦌).obj X :=
  fun n X ↦ Endofunctor.iterate.unfold Y (η.app X) (n + 1)

end point

/-- The coface obtained by inserting `η : 𝟭 C ⟶ Y` into one factor of a positive
iterate. -/
@[stacks 0G5N "positive iterate coface map"]
def coface {Y : C ⥤ C} (η : 𝟭 C ⟶ Y) (n : ℕ) (j : Fin (n + 2)) :
    Y ⁺⦋n⦌ ⟶ Y ⁺⦋n + 1⦌ :=
  match n with
  | 0 =>
      Fin.lastCases
        ((Functor.rightUnitor Y).inv ≫ Functor.whiskerLeft Y η)
        (fun _ ↦ (Functor.leftUnitor Y).inv ≫ Functor.whiskerRight η Y)
        j
  | n + 1 =>
      Fin.lastCases
        ((Functor.rightUnitor (Y ⁺⦋n + 1⦌)).inv ≫
          Functor.whiskerLeft (Y ⁺⦋n + 1⦌) η)
        (fun i ↦ Functor.whiskerRight (coface η n i) Y)
        j

/-- The codegeneracy obtained by multiplying two adjacent factors of a positive iterate. -/
@[stacks 0G5N "positive iterate codegeneracy map"]
def codegeneracy {Y : C ⥤ C} (μ : Y ⋙ Y ⟶ Y) (n : ℕ) (j : Fin (n + 1)) :
    Y ⁺⦋n + 1⦌ ⟶ Y ⁺⦋n⦌ :=
  match n with
  | 0 => μ
  | n + 1 =>
      Fin.lastCases
        ((Functor.associator (Y ⁺⦋n⦌) Y Y).hom ≫
          Functor.whiskerLeft (Y ⁺⦋n⦌) μ)
        (fun i ↦ Functor.whiskerRight (codegeneracy μ n i) Y)
        j

namespace coface

end coface

namespace codegeneracy

end codegeneracy

end IteratedEndofunctor

end CategoryTheory
