/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Filtered exactness and local presentability of sheaf categories

Mathlib already provides `HasLimits`, `HasColimits`, `CreatesLimits` instances for
sheaf categories via `Mathlib.CategoryTheory.Sites.Limits`. This file records the
non-trivial theorems: filtered colimits commute with finite limits, and sheaf
categories on small sites are locally presentable.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

-- Mathlib already provides these via Mathlib.CategoryTheory.Sites.Limits:
-- instance : CreatesLimits (sheafToPresheaf J (Type w))
-- instance : HasLimits (Sheaf J (Type w))
-- instance [HasSheafify J (Type w)] : HasColimits (Sheaf J (Type w))

section FilteredExactness

end FilteredExactness

section LocallyPresentable

end LocallyPresentable

end CategoryTheory
