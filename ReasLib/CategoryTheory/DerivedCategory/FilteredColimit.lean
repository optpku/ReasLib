/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Filtered colimits of derived Hom-sets

@stack 0DHX

The derived-category computations used in filtered base-change arguments usually produce a
concrete cocone of stage Hom-sets.  This leaf records the reusable set-level comparison once and
for all.  It has no ring, tensor, or model assumptions: a chapter supplies the stage diagram, its
map to the target Hom-set, and the `IsColimit` certificate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.DerivedCategory.FilteredColimit

variable {I : Type v} [Category.{w} I]

namespace HomComparison

variable {F : I ⥤ Type u} {T : Type u} 

section

variable [IsFilteredOrEmpty I]

end

end HomComparison

end CategoryTheory.DerivedCategory.FilteredColimit
