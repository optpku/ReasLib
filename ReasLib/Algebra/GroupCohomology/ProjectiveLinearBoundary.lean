/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarKernel
public import ReasLib.Algebra.GroupCohomology.Nonabelian
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The action on units for projective linear cohomology

A group acting on a field by semiring maps induces an action on the field's
multiplicative group of units. The instance in this module gives the field
units the action used as coefficients in group cohomology. The imports also
make available the scalar kernel of the projection from the general linear
group to the projective linear group, nonabelian cohomology, and low-degree
group cohomology.
-/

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
