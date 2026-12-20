/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.OutputLeastSquares
public import ReasLib.LinearAlgebra.Matrix.Diffusion
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Output least squares for path diffusion

A strictly positive conductivity sample specifies the stiffness matrix of a
one-dimensional grid. Its inverse applied to the experiment's right-hand side
gives the discrete state, and the observation matrix maps that state to the
predicted data. A conductivity estimate minimizes the sum of half the squared
observation residual and the weighted penalty over the positive samples.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 6.
-/

public section

namespace PathDiffusion

/-- Strictly positive conductivity samples on the `n + 1` intervals of a one-dimensional grid. -/
abbrev PositiveConductivity (n : ℕ) :=
  {κ : Fin (n + 1) → ℝ // ∀ i, 0 < κ i}

/-- The discrete right-hand side, observation matrix, and observed data for a path-diffusion
experiment with `n` state coordinates and `m` observation coordinates. -/
structure Experiment (n m : ℕ) where
  /-- The right-hand side of the discrete stiffness equation. -/
  rhs : Fin n → ℝ
  /-- The matrix mapping discrete states to observation vectors. -/
  observationMatrix : Matrix (Fin m) (Fin n) ℝ
  /-- The observed vector used in the least-squares residual. -/
  data : Fin m → ℝ

namespace Experiment

variable {n m : ℕ}

/-- Replace the observed data while preserving the right-hand side and observation matrix. -/
def withData (experiment : Experiment n m) (data : Fin m → ℝ) : Experiment n m :=
  { experiment with data := data }

/-- The experiment observation operator is the matrix action on the discrete state. -/
@[expose] def observe (experiment : Experiment n m) : (Fin n → ℝ) → Fin m → ℝ :=
  fun u ↦ Matrix.mulVec experiment.observationMatrix u

/-- The exact discrete state for a positive conductivity sample is obtained by inverting the
path stiffness matrix. -/
@[expose] noncomputable def exactState (experiment : Experiment n m) :
    PositiveConductivity n → Fin n → ℝ :=
  fun κ ↦ Matrix.mulVec (Matrix.pathStiffness n κ)⁻¹ experiment.rhs

/-- The predicted observation for each conductivity sample, obtained by observing its exact state. -/
@[expose] noncomputable def parameterToObservation (experiment : Experiment n m) :
    PositiveConductivity n → Fin m → ℝ :=
  experiment.observe ∘ experiment.exactState

/-- The regularized output-least-squares objective combines half the squared residual norm
against the observed data with the penalty `J` weighted by `α`. -/
@[expose] noncomputable def objective (experiment : Experiment n m)
    (J : PositiveConductivity n → ℝ) (α : ℝ) :
    PositiveConductivity n → ℝ :=
  OutputLeastSquares.objective experiment.parameterToObservation experiment.data J α

/-- The experiment observation operator is matrix multiplication by `observationMatrix`. -/
@[simp] theorem observe_apply (experiment : Experiment n m) (u : Fin n → ℝ) :
    experiment.observe u = Matrix.mulVec experiment.observationMatrix u :=
  rfl

/-- The exact discrete state is the inverse-stiffness action on the experiment right-hand side. -/
@[simp] theorem exactState_apply (experiment : Experiment n m) (κ : PositiveConductivity n) :
    experiment.exactState κ = Matrix.mulVec (Matrix.pathStiffness n κ)⁻¹ experiment.rhs :=
  rfl

/-- The exact discrete state solves the experiment stiffness equation. -/
theorem pathStiffness_mulVec_exactState (experiment : Experiment n m)
    (κ : PositiveConductivity n) :
    Matrix.mulVec (Matrix.pathStiffness n κ) (experiment.exactState κ) = experiment.rhs := by
  have hdet : IsUnit (Matrix.pathStiffness n κ).det := by
    exact (Matrix.pathStiffness n κ).isUnit_iff_isUnit_det.mp
      ((Matrix.pathStiffness_posDef_of_pos n κ κ.2).isUnit)
  rw [exactState_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- The parameter-to-observation map is the composition of the experiment observation
operator with the exact discrete state map. -/
theorem parameterToObservation_eq_comp (experiment : Experiment n m) :
    experiment.parameterToObservation = experiment.observe ∘ experiment.exactState :=
  rfl

/-- At each conductivity sample, the predicted observation is the observation matrix action on
its exact discrete state. -/
@[simp] theorem parameterToObservation_apply (experiment : Experiment n m)
    (κ : PositiveConductivity n) :
    experiment.parameterToObservation κ = experiment.observe (experiment.exactState κ) :=
  rfl

/-- The objective at a conductivity sample is half the squared observation residual norm plus
the weighted penalty at that sample. -/
@[simp] theorem objective_apply (experiment : Experiment n m) (J : PositiveConductivity n → ℝ)
    (α : ℝ) (κ : PositiveConductivity n) :
    experiment.objective J α κ =
      (1 / 2 : ℝ) * ‖experiment.parameterToObservation κ - experiment.data‖ ^ 2 + α * J κ :=
  OutputLeastSquares.objective_apply experiment.parameterToObservation experiment.data J α κ

/-- A strictly positive conductivity sample is an estimate when it globally minimizes the
experiment's output-least-squares objective with penalty `J` weighted by `α`. -/
@[expose] def IsEstimate (experiment : Experiment n m) (J : PositiveConductivity n → ℝ)
    (α : ℝ) (κHat : PositiveConductivity n) : Prop :=
  IsMinOn (experiment.objective J α) Set.univ κHat

/-- A conductivity sample is an estimate exactly when the regularized experiment objective
attains its minimum there over all strictly positive conductivity samples. -/
theorem isEstimate_iff (experiment : Experiment n m) (J : PositiveConductivity n → ℝ)
    (α : ℝ) (κHat : PositiveConductivity n) :
    experiment.IsEstimate J α κHat ↔ IsMinOn (experiment.objective J α) Set.univ κHat :=
  Iff.rfl

end Experiment

end PathDiffusion
