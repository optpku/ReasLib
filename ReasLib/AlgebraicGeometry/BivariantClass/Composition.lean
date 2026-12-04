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

/-!
# Base change for bivariant composition

Given morphisms `Y ⟶ Z` and `Z' ⟶ Z` of schemes over `S`, this module shows
that the projection `Z' ×[Z] Y ⟶ Y` is locally of finite type whenever
`Z' ⟶ Z` is locally of finite type. The projection is the base change of
`Z' ⟶ Z` along `Y ⟶ Z`.
-/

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
