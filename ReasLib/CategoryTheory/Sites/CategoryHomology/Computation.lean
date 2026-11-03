/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.CategoryHomology.Bar.DeltaFunctor
public import ReasLib.CategoryTheory.Sites.CategoryHomology.Derived
public import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation of category homology by the bar complex

The explicit composable-arrow bar complex computes the canonical left-derived colimit category
homology.  The comparison is deliberately proposition-valued until a concrete comparison map is
needed by a downstream construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v u' v' w

namespace CategoryTheory.CategoryHomology

variable {C : Type u} [Category.{v} C]
variable [UnivLE.{max u v, w}]
variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (Cᵒᵖ ⥤ AddCommGrpCat.{w})]

section Map

variable {C' : Type u'} [Category.{v'} C']
variable [UnivLE.{max u' v', w}]
variable [HasColimitsOfShape C'ᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (C'ᵒᵖ ⥤ AddCommGrpCat.{w})]

end Map

end CategoryTheory.CategoryHomology
