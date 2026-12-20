/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Shifted Morphism Groups as Additive Category Objects

This leaf bundles shifted morphism groups in `AddCommGrpCat` and exposes their functoriality in
both variables. It is independent of derived categories and Ext spectral sequences.
-/

open CategoryTheory

universe v u

namespace CategoryTheory.ShiftedHom

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- A shifted morphism group bundled as an object of `AddCommGrpCat`. -/
@[stacks 0G1X, stacks 0G1Y, stacks 0G1Z, stacks 0G20]
abbrev addCommGrp (X Y : C) (n : ℤ) : AddCommGrpCat.{v} :=
  AddCommGrpCat.of (ShiftedHom X Y n)

end CategoryTheory.ShiftedHom
