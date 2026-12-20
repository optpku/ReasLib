/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# A low-degree fork for cosimplicial objects

For a cosimplicial object `S`, `lowDegreeFork` uses the coface `S.δ 1` from
degree zero to degree one as a fork over the cofaces `S.δ 2` and `S.δ 1` from
degree one to degree two. The coface identity makes the two composites equal.
-/

@[expose] public section

universe v u

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]

/-- The first coface of a cosimplicial object forms a fork over the next two cofaces. -/
def lowDegreeFork (S : CosimplicialObject C) :
    Limits.Fork (S.δ (2 : Fin 3)) (S.δ (1 : Fin 3)) :=
  Limits.Fork.ofι (S.δ (1 : Fin 2)) (S.δ_comp_δ (le_refl (1 : Fin 2)))

end CategoryTheory.CosimplicialObject
