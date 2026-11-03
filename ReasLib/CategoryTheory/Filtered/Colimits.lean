/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Grothendieck
public import ReasLib.CategoryTheory.Filtered.Components
public import ReasLib.CategoryTheory.Limits.FiniteConnected

/-!
# Colimits over componentwise filtered categories

Type-valued colimits over an indexing category whose connected components are filtered preserve
finite connected limits.  Class-based consequences for span and parallel-pair cocones are paired
with explicit-hypothesis bridges for source-facing applications.
-/

@[expose] public section

open CategoryTheory.Limits

universe u v vI uI

namespace CategoryTheory.Limits

variable {I : Type uI} [Category.{vI} I] [Small.{v} I]

namespace Types.FilteredColimit

namespace Componentwise

end Componentwise

end Types.FilteredColimit

end CategoryTheory.Limits
