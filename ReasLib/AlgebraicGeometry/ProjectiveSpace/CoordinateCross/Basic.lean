/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.RingTheory.GradedAlgebra.Quotient

/-!
# The coordinate cross in standard projective space

The coordinate cross is the projective spectrum of the homogeneous quotient
by the products `T_i * T_j` for `i > j > 0`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.CoordinateCross

/-- The homogeneous generators `T_i * T_j` of the coordinate cross, indexed by pairs
of homogeneous coordinates with `0 < j.val` and `j.val < i.val`. -/
def generators (k : Type u) [Field k] (n : ℕ) :
    Set (MvPolynomial (Fin (n + 1)) k) :=
  Set.image (fun indices : Fin (n + 1) × Fin (n + 1) ↦
      coordinate n indices.1 * coordinate n indices.2)
    {indices | 0 < indices.2.val ∧ indices.2.val < indices.1.val}

end AlgebraicGeometry.ProjectiveSpace.CoordinateCross
