/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace.Line
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.Map
public import ReasLib.Topology.KrullDimension.ProperIntersection

/-!
# Imports for proper intersection and projective endomorphisms

This module re-exports algebraically closed fields, projective lines presented
by two-dimensional quotients, and projective classes of nonzero linear
endomorphisms. It also exports the Krull-dimension inequality that defines
proper intersection of closed subsets.
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace
open ProjectiveSpace.VectorSpace

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Nontrivial V]

end AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism
