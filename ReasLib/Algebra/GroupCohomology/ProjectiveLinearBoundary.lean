/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarKernel
public import ReasLib.Algebra.GroupCohomology.Nonabelian
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

@[expose] public section

universe u v

open scoped MatrixGroups

namespace GroupCohomology

variable {G : Type u} {R : Type v} [Group G] [Field R] [MulSemiringAction G R]

/-- The action on units induced by a group acting on a field. -/
instance galoisUnitsAction : MulDistribMulAction G Rˣ :=
  Units.mulDistribMulActionRight

end GroupCohomology

end
