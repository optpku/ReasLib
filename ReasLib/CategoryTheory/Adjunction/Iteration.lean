/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Endofunctor.Iteration.Positive
public import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Iterating the unit of an adjunction

This file owns the alternating positive iteration of an adjunction unit.  For `U ⊣ V`, its
components map `V.obj X` into `V` applied to each positive iterate of the comonad endofunctor
`V ⋙ U`.  Algebraic resolutions can specialize this construction without rebuilding an
elementwise recursion.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.IteratedEndofunctor

universe uA uS vA vS

namespace CategoryTheory.Adjunction.unit

variable {A : Type uA} {S : Type uS} [Category.{vA} A] [Category.{vS} S]
variable {U : S ⥤ A} {V : A ⥤ S}

/-- The component of the iterated adjunction unit at `X`, landing in the right-adjoint image of
the corresponding positive comonad iterate. -/
@[stacks 08ND "component of an iterated adjunction unit"]
def iterateApp (adj : U ⊣ V) (X : A) :
    (n : ℕ) → V.obj X ⟶ V.obj (((V ⋙ U) ⁺⦋n⦌).obj X)
  | 0 => adj.unit.app (V.obj X)
  | n + 1 =>
      iterateApp adj X n ≫
        adj.unit.app (V.obj (((V ⋙ U) ⁺⦋n⦌).obj X))

end CategoryTheory.Adjunction.unit
