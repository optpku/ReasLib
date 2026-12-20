/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Limits

/-!
# Comparing selected essentially constant values with chosen (co)limits

An essentially constant presentation supplies an explicit colimit cocone or limit cone. This
file compares its selected apex with mathlib's chosen `colimit` or `limit` and records the
component formulas needed by downstream calculations.
-/

@[expose] public section

open CategoryTheory.Limits

universe uI vI uC vC

namespace CategoryTheory

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]

namespace IsFiltered.IsEssentiallyConstant

/-- The canonical comparison from the apex selected by an essentially constant presentation to
mathlib's chosen colimit. -/
noncomputable def colimitIso {M : I ⥤ C} (hM : IsFiltered.IsEssentiallyConstant M)
    [HasColimit M] :
    hM.colimitCocone.cocone.pt ≅ colimit M :=
  (colimit.isoColimitCocone hM.colimitCocone).symm

namespace colimitIso

end colimitIso

end IsFiltered.IsEssentiallyConstant

namespace IsCofiltered.IsEssentiallyConstant

/-- The canonical comparison from mathlib's chosen limit to the apex selected by an essentially
constant presentation. -/
noncomputable def limitIso {M : I ⥤ C} (hM : IsCofiltered.IsEssentiallyConstant M)
    [HasLimit M] :
    limit M ≅ hM.limitCone.cone.pt :=
  limit.isoLimitCone hM.limitCone

namespace limitIso

end limitIso

end IsCofiltered.IsEssentiallyConstant

end CategoryTheory

