/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Over.FilteredColimit

/-!
# Finitely presentable objects over a target

This leaf turns finite presentability in the ambient category into
factorization through a selected filtered colimit presentation over a fixed
target.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace CategoryTheory.ObjectProperty.Over

variable {C : Type u} [Category.{u} C] {X : C}

end CategoryTheory.ObjectProperty.Over
