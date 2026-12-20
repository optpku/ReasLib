/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.Algebra.Category.ModuleCat.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Termwise-flat simplicial objects

Flatness of a simplicial object is a degreewise property of its values.  The categorical owner is
independent of modules; the `ModuleCat` API below identifies it with ordinary module flatness.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory
open scoped Simplicial

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A simplicial object is termwise flat when each of its values is a flat object. -/
@[stacks 08QD "termwise-flat simplicial object"]
def IsTermwiseFlat (X : SimplicialObject C) : Prop :=
  ∀ n : ℕ, IsFlat (X _⦋n⦌)

namespace IsTermwiseFlat

end IsTermwiseFlat

variable {R : Type u} [CommRing R]

end CategoryTheory.SimplicialObject
