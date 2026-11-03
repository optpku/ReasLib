/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# The identity embedding into an induced bicategory

This leaf supplies the canonical strict pseudofunctor from a bicategory to
the induced bicategory on its own object type and identity object map.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Bicategory

universe w v u

namespace Bicategory.InducedBicategory

end Bicategory.InducedBicategory

end CategoryTheory
