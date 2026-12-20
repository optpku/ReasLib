/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Defs
public import ReasLib.Probability.Process.Euclidean

/-!
# Coefficient conditions for stochastic differential equations

This module defines time-dependent drift and diffusion coefficients in real
coordinate spaces, with separate state and driver dimensions for the diffusion
coefficient. The SDE conditions impose uniform spatial Lipschitz and linear
growth bounds and measurability in time at each fixed state. The Stroock–Varadhan
growth condition at time zero gives quadratic bounds on the diffusion matrix
entries and linear bounds on the drift components.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 26.
-/

@[expose] public section

namespace ProbabilityTheory

/-- The Euclidean coordinate state space of real-valued functions on `Fin n`. -/
abbrev StroockVaradhanState (n : ℕ) :=
  Fin n → ℝ

/-- The canonical space of continuous paths from nonnegative time into the real coordinate
state space of dimension `n`. -/
abbrev StroockVaradhanPathSpace (n : ℕ) :=
  ProbabilityTheory.EuclideanPathSpace n

/-- A diffusion-matrix coefficient assigns a real entry to each nonnegative time, real
coordinate state, and pair of coordinate indices. -/
abbrev StroockVaradhanDiffusionMatrixCoeff (n : ℕ) :=
  NNReal → (Fin n → ℝ) → Fin n → Fin n → ℝ

/-- A drift coefficient assigns a real component to each nonnegative time, real coordinate
state, and coordinate index. -/
abbrev StroockVaradhanDriftCoeff (n : ℕ) :=
  NNReal → (Fin n → ℝ) → Fin n → ℝ

variable {n : ℕ}

/-- The Stroock--Varadhan growth condition asks for a single nonnegative real constant
that bounds the absolute values of all diffusion-matrix entries at time zero by
`C * (1 + ‖x‖ ^ 2)` and of all drift components at time zero by `C * (1 + ‖x‖)`
at every state `x`. -/
def StroockVaradhanGrowthCondition
    (a : StroockVaradhanDiffusionMatrixCoeff n) (b : StroockVaradhanDriftCoeff n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ x : StroockVaradhanState n, ∀ i j : Fin n, |a 0 x i j| ≤ C * (1 + ‖x‖ ^ 2)) ∧
    ∀ x : StroockVaradhanState n, ∀ i : Fin n, |b 0 x i| ≤ C * (1 + ‖x‖)

/-- A diffusion coefficient assigns a real matrix entry to each nonnegative time, state,
state coordinate in `Fin n`, and driver coordinate in `Fin m`. -/
abbrev SDEDiffusionCoeff (n m : ℕ) :=
  NNReal → StroockVaradhanState n → Fin n → Fin m → ℝ

variable {m : ℕ}

/-- The sum of the drift and diffusion difference norms is bounded by `K` times the
spatial distance, uniformly over all nonnegative times. -/
def SDESpaceLipschitzWith
    (K : ℝ) (b : StroockVaradhanDriftCoeff n) (σ : SDEDiffusionCoeff n m) : Prop :=
  ∀ x x' : StroockVaradhanState n, ∀ t : NNReal,
    ‖σ t x - σ t x'‖ + ‖b t x - b t x'‖ ≤ K * ‖x - x'‖

/-- The drift and diffusion satisfy a linear-growth estimate with constant `K`. The sum
of their squared norms is bounded by `K ^ 2 * (1 + ‖x‖ ^ 2)` uniformly in time. -/
def SDELinearGrowthWith
    (K : ℝ) (b : StroockVaradhanDriftCoeff n) (σ : SDEDiffusionCoeff n m) : Prop :=
  ∀ x : StroockVaradhanState n, ∀ t : NNReal,
    ‖σ t x‖ ^ 2 + ‖b t x‖ ^ 2 ≤ K ^ 2 * (1 + ‖x‖ ^ 2)

/-- For each fixed spatial state, the drift and diffusion coefficients are both measurable
as functions of nonnegative time. -/
def SDETimeMeasurable (b : StroockVaradhanDriftCoeff n) (σ : SDEDiffusionCoeff n m) : Prop :=
  (∀ x : StroockVaradhanState n, Measurable fun t : NNReal ↦ b t x) ∧
    ∀ x : StroockVaradhanState n, Measurable fun t : NNReal ↦ σ t x

end ProbabilityTheory
