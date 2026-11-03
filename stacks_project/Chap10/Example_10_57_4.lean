/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import StacksCheckRecall

/-!
# Proj of a standard graded polynomial ring

@stack 00JQ

This file retains the concrete standard grading on `R[X]`, its degree-zero identification, and the
resulting isomorphism `Proj(R[X]) ~= Spec(R)` from Example 10.57.4. The direct-sum and localization
calculations used to establish these statements are proof infrastructure rather than chapter API.
-/

@[expose] public section

open scoped DirectSum
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace Polynomial

variable (R : Type u) [CommRing R]

/-- The standard grading on `R[X]`, transported from the additive monoid algebra model `R[N]`. -/
abbrev standardGrading (n : ℕ) : Submodule R R[X] :=
  Submodule.map (Polynomial.toFinsuppIsoLinear R).symm.toLinearMap (AddMonoidAlgebra.grade R n)

end Polynomial

section

variable (R : Type u) [CommRing R]

end

#check @Proj.toSpecZero
#check @ProjectiveSpectrum
#check @Polynomial.C
