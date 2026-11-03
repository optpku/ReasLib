/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Compact Limits in `TopCat`

Compactness of limiting cones over compact Hausdorff spaces is independent of
cofilteredness. This leaf keeps that general result separate from descent
statements for cofiltered diagrams.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v w

namespace TopCat

variable {X Y Z : TopCat.{u}}

namespace IsLimit

variable {J : Type v} [Category.{w} J]
variable {F : J ⥤ TopCat.{max v u}} {C : Cone F}

end IsLimit

variable {J : Type v} [Category.{w} J]
variable (F : J ⥤ TopCat.{max u v})

end TopCat
