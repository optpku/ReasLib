/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Recognition of Limits in `TopCat`

This leaf turns a limiting cone of underlying types plus a preimage-basis
description into a limiting cone in `TopCat`. It does not require the index
category to be cofiltered.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace

universe u v w

namespace TopCat

namespace Cone

variable {J : Type v} [Category.{w} J]
variable {F : J ⥤ TopCat.{max v u}} (c : Cone F)

end Cone

end TopCat
