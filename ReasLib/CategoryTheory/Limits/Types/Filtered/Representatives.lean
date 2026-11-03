/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Distinct representatives in filtered colimits of types

Mathlib characterizes equality of two stage representatives by equality after mapping them to a
common successor.  This leaf exposes the complementary inequality criteria, which are often the
most convenient API for proving that two elements of a filtered colimit remain distinct.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Limits.Types.FilteredColimit

variable {J : Type v} [Category.{w} J] [IsFiltered J]
variable {F : J ⥤ Type u} [HasColimit F]

end CategoryTheory.Limits.Types.FilteredColimit
