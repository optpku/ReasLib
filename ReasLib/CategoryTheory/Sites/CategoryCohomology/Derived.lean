/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.CategoryTheory.Preadditive.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Category cohomology as a right-derived limit

For an additive presheaf on `C`, category cohomology is the ordinary right-derived functor of
`lim : (Cᵒᵖ ⥤ AddCommGrpCat) ⥤ AddCommGrpCat`.  The explicit composable-arrow model is kept in
`CategoryCohomology.Bar`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace CategoryTheory.CategoryCohomology

variable {C : Type u} [Category.{v} C]
variable [HasLimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasInjectiveResolutions (Cᵒᵖ ⥤ AddCommGrpCat.{w})]

end CategoryTheory.CategoryCohomology
