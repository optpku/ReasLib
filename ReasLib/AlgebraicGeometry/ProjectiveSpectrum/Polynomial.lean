/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The projective spectrum of a standard graded polynomial ring

The standard grading on a univariate polynomial ring identifies its degree-zero
piece with the coefficient ring and gives the canonical Proj-to-Spec morphism.
-/

@[expose] public section

open scoped DirectSum
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.PolynomialProj

variable (A : Type u) [CommRing A]

/-- The standard grading on `A[X]`, in which `X` has degree one. -/
abbrev standardGrading (n : ℕ) : Submodule A (Polynomial A) :=
  Submodule.map (Polynomial.toFinsuppIsoLinear A).symm.toLinearMap
    (AddMonoidAlgebra.grade A n)

/-- The standard polynomial grading is an internal direct-sum decomposition. -/
theorem standardGrading_isInternal : DirectSum.IsInternal (standardGrading A) := by
    let e := Polynomial.toFinsuppIsoLinear A
    let o := Submodule.orderIsoMapComap e.symm
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
      (AddMonoidAlgebra.grade A : ℕ → Submodule A (AddMonoidAlgebra A ℕ))).mp
      (AddMonoidAlgebra.grade.isInternal (R := A) (ι := ℕ))
    refine ⟨?_, ?_⟩
    · rw [show standardGrading A = o ∘ AddMonoidAlgebra.grade A by
        funext n; rfl]
      exact (iSupIndep_map_orderIso_iff o).mpr h.1
    · rw [show standardGrading A = o ∘ AddMonoidAlgebra.grade A by
        funext n; rfl]
      change (⨆ i, o (AddMonoidAlgebra.grade A i)) = ⊤
      exact (o.map_iSup (AddMonoidAlgebra.grade A)).symm.trans
        ((congrArg o h.2).trans o.map_top)

end AlgebraicGeometry.PolynomialProj
