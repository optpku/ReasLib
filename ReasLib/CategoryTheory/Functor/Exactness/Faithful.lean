/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import ReasLib.CategoryTheory.Functor.Exactness.Additive

/-!
# Faithfulness from exactness

This leaf records the kernel criterion for faithfulness of an exact functor between
abelian categories.
-/

@[expose] public section

open CategoryTheory.Limits

namespace CategoryTheory.Functor

open Abelian Limits

end CategoryTheory.Functor
