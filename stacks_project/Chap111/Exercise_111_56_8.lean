/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.PlaneCurve.Rational
import StacksCheckRecall

/-!
# Exercise 111.56.8

An explicit irreducible homogeneous form of degree `100` whose associated
abstract curve has genus `0`.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpace.PlaneCurve

noncomputable section

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

#check (AlgebraicGeometry.ProjectiveSpace.PlaneCurve.rationalForm_eq k 99 :
  AlgebraicGeometry.ProjectiveSpace.PlaneCurve.rationalForm k 99 =
    MvPolynomial.X 1 ^ 100 - MvPolynomial.X 0 ^ 99 * MvPolynomial.X 2)

/- Exercise 111.56.8
The normalized curve associated to the degree-100 rational plane form has genus zero. -/

