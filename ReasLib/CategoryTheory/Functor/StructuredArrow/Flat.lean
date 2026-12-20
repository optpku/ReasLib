/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
public import ReasLib.CategoryTheory.Filtered.ParallelPairCocones
public import ReasLib.CategoryTheory.Filtered.SpanCocones
import Mathlib.Tactic.CrossRefAttribute

/-!
# Filteredness properties of opposite structured-arrow categories

This module records the weak-cocone and filteredness consequences of finite
limit hypotheses for `StructuredArrow V u`. The weak-cocone classes are owned
by `ReasLib.CategoryTheory.Filtered`; this leaf only transports them through
the standard comma-category construction.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe uC vC uD vD

namespace CategoryTheory.StructuredArrow.Op

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

section

variable (u : C ⥤ D) (V : D)
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

#guard_msgs(drop info) in
#synth HasSpanCocones (StructuredArrow V u)ᵒᵖ

end

section

variable (u : C ⥤ D) (V : D) [RepresentablyFlat u]

#guard_msgs(drop info) in
#synth IsFiltered (StructuredArrow V u)ᵒᵖ

end

end CategoryTheory.StructuredArrow.Op
