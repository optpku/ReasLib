/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Inseparable

/-!
# Specialization in limits of topological spaces

This file relates specialization in the vertex of a limiting cone to
specialization after its projection maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace TopCat.IsLimit

variable {J : Type v} [Category.{w} J] {F : J ⥤ TopCat.{u}}

end TopCat.IsLimit
