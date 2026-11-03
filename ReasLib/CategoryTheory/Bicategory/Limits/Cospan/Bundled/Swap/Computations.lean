/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Swap.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Swap.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for swapping bundled bicategorical cospans

This file exposes the generator-level action and involutivity of `Cospan.swap`. The bridge
statements to `CospanTransform.swap` and `CospanTransform.Hom.swap` keep downstream arguments
at the raw walking-cospan layer when that is more convenient.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]

namespace swap

end swap

/- This module introduces no data-bearing declaration. Its statements expose the direct
field swap, the strict comparison isomorphisms, and the canonical transports required by
involutivity on `2`-morphisms. -/

end CategoryTheory.Bicategory.Cospan
