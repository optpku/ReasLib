/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Reindex
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/-- The source projection from a locally finite-type base change is locally of finite type. -/
theorem locallyOfFiniteTypeBaseChangeToSource
    {S : Scheme.{u}} {Y Z Z' : Over S} (g : Y ⟶ Z) (h : Z' ⟶ Z)
    [LocallyOfFiniteType h.left] :
    LocallyOfFiniteType (ComponentRestriction.baseChangeToSource g h).left := by
  change LocallyOfFiniteType (pullback.snd h.left g.left)
  infer_instance

namespace Nonnegative

end Nonnegative

end AlgebraicGeometry.BivariantClass
