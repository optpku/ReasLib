/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import ReasLib.CategoryTheory.Functor.Algebraic.Basic

/-!
# An abelian group family for pointwise products

This module supplies a space and a family of coefficient groups for the
pointwise product construction. `twoPointTrivial` is the indiscrete space on
`Fin 2`, with only the empty set and the whole space open. The family
`constantInt` assigns the additive group of integers to each point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat

noncomputable section

universe u

namespace TopCat.Presheaf.PointwiseProduct

/-- The indiscrete two-point topological space. -/
abbrev twoPointTrivial : TopCat.{0} := trivial.obj (Fin 2)

/-- The constant family of integer additive commutative groups on the indiscrete two-point space. -/
def constantInt : twoPointTrivial → AddCommGrpCat.{0} :=
  fun _ ↦ AddCommGrpCat.of ℤ

end TopCat.Presheaf.PointwiseProduct

end

end
