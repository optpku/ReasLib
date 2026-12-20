/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Coverage

/-!
# Zeroth Čech cohomology of a covering family

For a type-valued presheaf and a chosen covering family in a coverage, `cechH0` is the type
of matching families of sections. A section over each member of the cover belongs to such a
family when the two sections for every pair agree after restriction along the projections
from their pullback over the covered object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w i

namespace CategoryTheory

/-- The zeroth Čech cohomology object for a chosen covering family is the subtype
of families of sections whose restrictions agree on every pairwise pullback. -/
def cechH0
    {C : Type u} [Category.{v} C]
    (J : Coverage C) (F : Cᵒᵖ ⥤ Type w)
    {I : Type i} {X : I → C} {U : C}
    (π : ∀ i, X i ⟶ U)
    (h𝒰 : Presieve.ofArrows X π ∈ J U)
    [∀ i j, HasPullback (π i) (π j)] :
    Type (max i w) :=
  {s : ∀ i, F.obj (op (X i)) //
    ∀ i j,
      F.map (pullback.fst (π i) (π j)).op (s i) =
        F.map (pullback.snd (π i) (π j)).op (s j)}

end CategoryTheory
