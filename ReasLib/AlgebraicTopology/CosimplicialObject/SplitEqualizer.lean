/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.LowDegree
public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer

/-!
# Low-degree cosimplicial forks and split equalizers

This module re-exports the low-degree fork of a cosimplicial object and Mathlib's
split equalizer API. The latter provides a criterion for a fork to be an equalizer
via a choice of retractions and shows that every functor preserves split equalizers.
-/

@[expose] public section

universe v u

namespace CategoryTheory.CosimplicialObject.SplitEqualizer

variable {C : Type u} [Category.{v} C]
variable (S : CosimplicialObject C)

end CategoryTheory.CosimplicialObject.SplitEqualizer
