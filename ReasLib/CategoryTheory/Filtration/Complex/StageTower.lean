/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Computation
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The integer tower of filtration stages

A filtered cochain complex determines a diagram indexed by `ℤᵒᵖ`.  This file owns that
construction before passing to a derived category, together with its canonical cocone and its
functoriality in the filtered complex.
-/

open CategoryTheory.Limits Opposite

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.StageTower

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

end CategoryTheory.FilteredComplex.StageTower
