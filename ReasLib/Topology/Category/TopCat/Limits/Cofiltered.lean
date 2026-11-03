/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Cofiltered
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cofiltered Limits of Topological Spaces

Reusable descent API for cofiltered limits in `TopCat`. General limit
recognition and compactness belong to `Limits.Recognition` and
`Limits.Compact` respectively.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace

universe u v w

namespace TopCat

namespace IsLimit

variable {J : Type v} [Category.{w} J] [IsCofiltered J]
variable {F : J ⥤ TopCat.{max v u}} {C : Cone F}

end IsLimit

end TopCat
