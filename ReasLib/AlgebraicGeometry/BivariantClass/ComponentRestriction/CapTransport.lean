/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback.Identity

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.ComponentRestriction

private theorem grading_cast_heq {M : ℤ → Type*} [∀ n, AddCommGroup (M n)]
    {a b : ℤ} (h : a = b) (x : M a) : HEq (AddEquiv.cast h x) x := by
  subst b
  rfl

end AlgebraicGeometry.BivariantClass.ComponentRestriction
