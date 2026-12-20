/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Category.Factorisation

@[expose] public section

/-!
# Morphisms factoring through an object property

The Type-valued `ObjectProperty.Factorisation` retains the chosen midpoint and maps.  The
MorphismProperty-valued `ObjectProperty.factorThru` records only existence and is stable under
arbitrary pre- and postcomposition.
@stack 0G90
-/

universe v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C]
variable (P Q : ObjectProperty C)
variable {W X Y Z : C} {f : X ⟶ Y}

/-- A factorisation of `f` whose midpoint satisfies `P`. -/
structure Factorisation {X Y : C} (f : X ⟶ Y) where
  /-- The underlying categorical factorisation. -/
  base : CategoryTheory.Factorisation f
  /-- The object property at the selected midpoint. -/
  mem : P base.mid

namespace Factorisation

/-- Enlarge the property satisfied by the midpoint of a factorisation. -/
def map {P Q : ObjectProperty C} (h : P ≤ Q) (F : P.Factorisation f) : Q.Factorisation f where
  base := F.base
  mem := h _ F.mem

end Factorisation

/-- The morphism property of maps admitting a factorisation through an object satisfying `P`. -/
@[stacks 0G90 "factorisation through an object property"]
def factorThru : MorphismProperty C :=
  fun _ _ f ↦ Nonempty (P.Factorisation f)

end CategoryTheory.ObjectProperty
