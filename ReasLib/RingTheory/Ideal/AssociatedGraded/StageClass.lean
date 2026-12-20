/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic

/-!
# Homogeneous Stage Classes in an Associated Graded Ring

This leaf owns the canonical comparison between the degree-`n` homogeneous
piece of the quotient-Rees model and `I ^ n / I ^ (n + 1)`.  It keeps the
representative, linear, kernel, and computation APIs together so consumers do
not rebuild quotient presentations in theorem-local helper files.

@stack 00K8
-/

@[expose] public section

noncomputable section

universe u

namespace Ideal.AssociatedGraded

variable {R : Type u} [CommRing R]

/-- The actual degree-`n` coefficient of a Rees element, viewed in the regular-module stage. -/
noncomputable def reesCoeffStage (I : Ideal R) (n : ℕ) :
    reesAlgebra I →ₗ[R] stage I R n :=
  ((Polynomial.lcoeff R n).comp (reesAlgebra I).val.toLinearMap).codRestrict
    (stage I R n) fun y ↦ by
      change y.1.coeff n ∈ Ideal.PowerSubmodule.stage I R n
      rw [Ideal.PowerSubmodule.stage_regular]
      exact y.2 n

/-- Coefficient extraction preserves the underlying element of `R`. -/
@[simp] theorem reesCoeffStage_coe (I : Ideal R) (n : ℕ) (y : reesAlgebra I) :
    (reesCoeffStage I n y : R) = y.1.coeff n := rfl

end Ideal.AssociatedGraded
