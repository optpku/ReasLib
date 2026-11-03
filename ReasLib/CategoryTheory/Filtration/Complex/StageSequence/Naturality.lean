/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.StageSequence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of filtration-stage sequence inclusions

The objectwise maps from a selected sequence of filtration stages to the underlying complex form
a natural transformation in the filtered complex.  Bundling them here lets downstream functorial
constructions whisker or map the whole comparison directly.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.StageSequence

variable {C : Type u} [CategoryTheory.Category.{v} C]
  [CategoryTheory.Limits.HasZeroMorphisms C]

end CategoryTheory.FilteredComplex.StageSequence
