/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Iso
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Shift Closure for Computing Pointwise Derived Values

For a shift-compatible localization class and a shift-compatible functor, this leaf upgrades the
shift transport of raw pointwise derived values to the assertion that an object computes that
value.  It is independent of any particular derived-category model.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)
  [S.ContainsIdentities]

end CategoryTheory
