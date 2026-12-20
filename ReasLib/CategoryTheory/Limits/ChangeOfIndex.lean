/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Comparison maps for change of indexing category

A natural transformation to or from a reindexed diagram induces a comparison between the chosen
(co)limits without requiring the reindexed diagram itself to have a chosen (co)limit.  Leg
computations and naturality in both diagrams are exposed explicitly.
-/

@[expose] public section

universe vI uI vJ uJ vK uK vC uC

open CategoryTheory

namespace CategoryTheory.Limits

variable {I : Type uI} [Category.{vI} I]
variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C]
variable {H : I ⥤ J}

section Colimits

variable {M : I ⥤ C} [HasColimit M]
variable {N : J ⥤ C} [HasColimit N]

/-- The comparison from `colimit M` to `colimit N` induced by
`t : M ⟶ H ⋙ N`. -/
noncomputable def colimitComparison (t : M ⟶ H ⋙ N) :
    colimit M ⟶ colimit N :=
  colimit.desc M ((Cocone.precompose t).obj ((colimit.cocone N).whisker H))

end Colimits

section Limits

variable {M : I ⥤ C} [HasLimit M]
variable {N : J ⥤ C} [HasLimit N]

/-- The comparison from `limit N` to `limit M` induced by
`t : H ⋙ N ⟶ M`. -/
noncomputable def limitComparison (t : H ⋙ N ⟶ M) :
    limit N ⟶ limit M :=
  (limit.isLimit M).map ((limit.cone N).whisker H) t

end Limits

section ColimitFunctors

end ColimitFunctors

section LimitFunctors

end LimitFunctors

end CategoryTheory.Limits
