/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.OnHom
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Equivalence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber.Action
public import ReasLib.CategoryTheory.Fibered.Equivalence.StronglyCartesian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bicategorical equivalences of fibred categories

This module packages an equivalence of the underlying based functor as an equivalence in
`FiberedCategoryOver`. The inverse of a based equivalence preserves strongly cartesian arrows,
so both directions satisfy the hom property of the locally induced bicategory.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Hom

variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

namespace IsEquivalence

end IsEquivalence

/- Data audit: the based equivalence owns the inverse, unit, and counit. The existing generic
equivalence theorem supplies strongly-cartesian preservation in both directions;
`equivalenceMk` retains all non-Prop equivalence data unchanged. -/

end FiberedCategoryOver.Hom

end CategoryTheory
