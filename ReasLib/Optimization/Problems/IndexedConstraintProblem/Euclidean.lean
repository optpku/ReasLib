/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.LinearizedFeasibility
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Euclidean coordinates for indexed constraints

The objective and constraints on `Fin n → ℝ` are transported to `EuclideanSpace`
using the coordinate equivalence. Differentiability and Fréchet derivative
pairings are preserved by this transport. In Euclidean coordinates each
linearized constraint pairing can be written as an inner product with the
corresponding gradient.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 8.2.
-/

@[expose] public section

noncomputable section

namespace ReasLib.IndexedConstraintProblem

variable {ι : Type*} {n : ℕ} {E I : Set ι}

/-- The objective of `problem`, transported to the Euclidean-space model used by mathlib's
gradient API. -/
def euclideanObjective
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) : EuclideanSpace ℝ (Fin n) → ℝ :=
  problem.objective ∘ EuclideanSpace.equiv (Fin n) ℝ

/-- The defining formula for `euclideanObjective`. -/
theorem euclideanObjective_eq
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) :
    problem.euclideanObjective =
      problem.objective ∘ EuclideanSpace.equiv (Fin n) ℝ :=
  rfl

/-- Evaluation formula for `euclideanObjective`. -/
@[simp] theorem euclideanObjective_apply
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (x : EuclideanSpace ℝ (Fin n)) :
    problem.euclideanObjective x =
      problem.objective ((EuclideanSpace.equiv (Fin n) ℝ) x) :=
  rfl

/-- Differentiability of the original objective at `xStar` is equivalent to differentiability of
its Euclidean transport at `WithLp.toLp 2 xStar`. -/
theorem differentiableAt_euclideanObjective_iff
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (xStar : Fin n → ℝ) :
    DifferentiableAt ℝ problem.euclideanObjective (WithLp.toLp 2 xStar) ↔
      DifferentiableAt ℝ problem.objective xStar := by
  have hcoord : (EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 xStar) = xStar := by
    change (WithLp.toLp 2 xStar).ofLp = xStar
    exact WithLp.ofLp_toLp 2 xStar
  have hdiffIff :
      DifferentiableAt ℝ (problem.objective ∘ EuclideanSpace.equiv (Fin n) ℝ)
        (WithLp.toLp 2 xStar) ↔
        DifferentiableAt ℝ problem.objective
          ((EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 xStar)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).comp_right_differentiableAt_iff
  simpa [euclideanObjective, hcoord] using hdiffIff

/-- The `i`-th constraint of `problem`, transported to the Euclidean-space model used by
mathlib's gradient API. -/
def euclideanConstraint
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (i : ι) : EuclideanSpace ℝ (Fin n) → ℝ :=
  problem.constraint i ∘ EuclideanSpace.equiv (Fin n) ℝ

/-- The defining formula for `euclideanConstraint`. -/
theorem euclideanConstraint_eq
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (i : ι) :
    problem.euclideanConstraint i =
      problem.constraint i ∘ EuclideanSpace.equiv (Fin n) ℝ :=
  rfl

/-- Evaluation formula for `euclideanConstraint`. -/
@[simp] theorem euclideanConstraint_apply
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (i : ι) (x : EuclideanSpace ℝ (Fin n)) :
    problem.euclideanConstraint i x =
      problem.constraint i ((EuclideanSpace.equiv (Fin n) ℝ) x) :=
  rfl

/-- Differentiability of the original `i`-th constraint at `xStar` is equivalent to
differentiability of its Euclidean transport at `WithLp.toLp 2 xStar`. -/
theorem differentiableAt_euclideanConstraint_iff
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (i : ι) (xStar : Fin n → ℝ) :
    DifferentiableAt ℝ (problem.euclideanConstraint i) (WithLp.toLp 2 xStar) ↔
      DifferentiableAt ℝ (problem.constraint i) xStar := by
  have hcoord : (EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 xStar) = xStar := by
    change (WithLp.toLp 2 xStar).ofLp = xStar
    exact WithLp.ofLp_toLp 2 xStar
  constructor
  · intro hdiffEuclidean
    have hdiffComp :
        DifferentiableAt ℝ ((problem.constraint i) ∘ EuclideanSpace.equiv (Fin n) ℝ)
          (WithLp.toLp 2 xStar) := by
      rwa [problem.euclideanConstraint_eq] at hdiffEuclidean
    have hdiffIff :
        DifferentiableAt ℝ ((problem.constraint i) ∘ EuclideanSpace.equiv (Fin n) ℝ)
          (WithLp.toLp 2 xStar) ↔
          DifferentiableAt ℝ (problem.constraint i)
            ((EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 xStar)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).comp_right_differentiableAt_iff
    have hdiff :
        DifferentiableAt ℝ (problem.constraint i)
          ((EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 xStar)) :=
      hdiffIff.1 hdiffComp
    simpa [hcoord] using hdiff
  · intro hdiff
    have hdiff' :
        DifferentiableAt ℝ (problem.constraint i)
          ((EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 xStar)) := by
      simpa [hcoord] using hdiff
    have hdiffIff :
        DifferentiableAt ℝ ((problem.constraint i) ∘ EuclideanSpace.equiv (Fin n) ℝ)
          (WithLp.toLp 2 xStar) ↔
          DifferentiableAt ℝ (problem.constraint i)
            ((EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 xStar)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).comp_right_differentiableAt_iff
    have hdiffComp :
        DifferentiableAt ℝ ((problem.constraint i) ∘ EuclideanSpace.equiv (Fin n) ℝ)
          (WithLp.toLp 2 xStar) :=
      hdiffIff.2 hdiff'
    rwa [problem.euclideanConstraint_eq]

/-- `linearizedConstraintPairing` equals the Fréchet derivative pairing of the
transported constraint at the corresponding Euclidean point and direction. -/
theorem linearizedConstraintPairing_eq_euclideanConstraint
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar d : Fin n → ℝ) (i : ι) :
    problem.linearizedConstraintPairing xStar d i =
      fderiv ℝ (problem.euclideanConstraint i) (WithLp.toLp 2 xStar) (WithLp.toLp 2 d) := by
  have hcoord (x : Fin n → ℝ) : (EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 x) = x := by
    change (WithLp.toLp 2 x).ofLp = x
    exact WithLp.ofLp_toLp 2 x
  have hcomp :
      fderiv ℝ (problem.euclideanConstraint i) (WithLp.toLp 2 xStar) =
        (fderiv ℝ (problem.constraint i) xStar).comp
          ((EuclideanSpace.equiv (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) := by
    have hcompEq :
        fderiv ℝ ((problem.constraint i) ∘ EuclideanSpace.equiv (Fin n) ℝ)
            (WithLp.toLp 2 xStar) =
          (fderiv ℝ (problem.constraint i) xStar).comp
            ((EuclideanSpace.equiv (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).comp_right_fderiv
    simpa [euclideanConstraint, hcoord xStar] using
      hcompEq
  rw [linearizedConstraintPairing_eq]
  have happly :
      fderiv ℝ (problem.euclideanConstraint i) (WithLp.toLp 2 xStar) (WithLp.toLp 2 d) =
        fderiv ℝ (problem.constraint i) xStar d := by
    simpa [ContinuousLinearMap.comp_apply, hcoord d] using
      congrArg (fun g : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ g (WithLp.toLp 2 d)) hcomp
  exact happly.symm

/-- Transporting the objective to Euclidean space preserves its Fréchet derivative
when the base point and direction are converted using `WithLp.toLp 2`. -/
theorem euclideanObjective_fderiv_eq
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar d : Fin n → ℝ) :
    fderiv ℝ problem.euclideanObjective (WithLp.toLp 2 xStar) (WithLp.toLp 2 d) =
      fderiv ℝ problem.objective xStar d := by
  have hcoordPoint (x : Fin n → ℝ) : (EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 x) = x := by
    change (WithLp.toLp 2 x).ofLp = x
    exact WithLp.ofLp_toLp 2 x
  have hcomp :
      fderiv ℝ problem.euclideanObjective (WithLp.toLp 2 xStar) =
        (fderiv ℝ problem.objective xStar).comp
          ((EuclideanSpace.equiv (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) := by
    have hcompEq :
        fderiv ℝ (problem.objective ∘ EuclideanSpace.equiv (Fin n) ℝ)
            (WithLp.toLp 2 xStar) =
          (fderiv ℝ problem.objective xStar).comp
            ((EuclideanSpace.equiv (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).comp_right_fderiv
    simpa [euclideanObjective, hcoordPoint xStar] using hcompEq
  simpa [ContinuousLinearMap.comp_apply, hcoordPoint d] using
    congrArg (fun g : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ g (WithLp.toLp 2 d)) hcomp

/-- The constraint derivative pairing is the Euclidean inner product of the transported
direction with the gradient of the transported constraint. -/
theorem linearizedConstraintPairing_eq_inner_gradient
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar d : Fin n → ℝ) (i : ι) :
    problem.linearizedConstraintPairing xStar d i =
      inner ℝ (WithLp.toLp 2 d)
        (gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar)) := by
  calc
    problem.linearizedConstraintPairing xStar d i
        = fderiv ℝ (problem.euclideanConstraint i) (WithLp.toLp 2 xStar) (WithLp.toLp 2 d) := by
            exact problem.linearizedConstraintPairing_eq_euclideanConstraint xStar d i
    _ = inner ℝ (WithLp.toLp 2 d)
          (gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar)) := by
            simpa using
              (inner_gradient_right (𝕜 := ℝ) (f := problem.euclideanConstraint i)
                (x := WithLp.toLp 2 d) (y := WithLp.toLp 2 xStar)).symm

end ReasLib.IndexedConstraintProblem
