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
@stack 0G5M

# Simplicial maps on positive endofunctor iterates

This leaf owns the face and degeneracy maps obtained from a counit-like and a
comultiplication-like natural transformation, together with their reusable simplicial
identities.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.IteratedEndofunctor

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace IteratedEndofunctor

/-- The face map obtained by applying `d : Y ⟶ 𝟭 C` to the factor indexed by `j`, counted from
the left. -/
@[stacks 0G5M "positive iterate face map"]
def face {Y : C ⥤ C} (d : Y ⟶ 𝟭 C) (n : ℕ) (j : Fin (n + 2)) :
    Y ⁺⦋n + 1⦌ ⟶ Y ⁺⦋n⦌ :=
  match n with
  | 0 =>
      Fin.lastCases
        (Functor.whiskerLeft Y d ≫ (Functor.rightUnitor Y).hom)
        (fun _ ↦ Functor.whiskerRight d Y ≫ (Functor.leftUnitor Y).hom)
        j
  | n + 1 =>
      Fin.lastCases
        (Functor.whiskerLeft (Y ⁺⦋n + 1⦌) d ≫
          (Functor.rightUnitor (Y ⁺⦋n + 1⦌)).hom)
        (fun i ↦ Functor.whiskerRight (face d n i) Y)
        j

/-- The degeneracy map obtained by applying `s : Y ⟶ Y ⋙ Y` to the factor indexed by `j`,
counted from the left. -/
@[stacks 0G5M "positive iterate degeneracy map"]
def degeneracy {Y : C ⥤ C} (s : Y ⟶ Y ⋙ Y) (n : ℕ) (j : Fin (n + 1)) :
    Y ⁺⦋n⦌ ⟶ Y ⁺⦋n + 1⦌ :=
  match n with
  | 0 => s
  | n + 1 =>
      Fin.lastCases
        (Functor.whiskerLeft (Y ⁺⦋n⦌) s ≫ (Functor.associator (Y ⁺⦋n⦌) Y Y).inv)
        (fun i ↦ Functor.whiskerRight (degeneracy s n i) Y)
        j

namespace face

end face

namespace degeneracy

end degeneracy

end IteratedEndofunctor

end CategoryTheory
