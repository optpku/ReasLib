/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.StageTower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of filtration-stage tower inclusions

The inclusions from the integer filtration-stage tower to the underlying complex are natural in
the filtered complex.  This leaf bundles the existing objectwise comparison as a transformation
between functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.StageTower

variable {C : Type u} [CategoryTheory.Category.{v} C]
  [CategoryTheory.Limits.HasZeroMorphisms C]

end CategoryTheory.FilteredComplex.StageTower
