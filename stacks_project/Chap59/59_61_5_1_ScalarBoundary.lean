/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap59.Lemma_59_61_5_Cohomology
public import ReasLib.Algebra.GroupCohomology.ProjectiveLinearBoundary
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

@[expose] public section

universe u v

open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

variable {R : Type u} [CommRing R]

#check (scalarToKer : ∀ d : ℕ,
  Rˣ → (mk : GL (Fin d) R →* PGL(d, R)).ker)

end Matrix.ProjGenLinGroup

namespace GroupCohomology

variable {G : Type u} {R : Type v} [Group G] [Field R] [MulSemiringAction G R]

#check (galoisUnitsAction : MulDistribMulAction G Rˣ)

end GroupCohomology

end
