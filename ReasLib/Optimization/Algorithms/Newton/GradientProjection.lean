/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Projected
public import ReasLib.Optimization.Constraints.ReducedHessian
public import ReasLib.Optimization.LineSearch.Profile
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gradient projection with a reduced Newton correction

An outer iteration first takes a projected gradient step. At the resulting
point, it applies the inverse reduced Hessian to the negative full gradient
to obtain a correction direction. The second update projects the point
obtained by moving along that direction. The exact line-search condition
compares the objective after projection at the selected step with its value
at every positive trial step.
-/

public section

noncomputable section

namespace GPRN

open scoped Matrix

universe u

variable {ι : Type u} [Fintype ι]

/-- At the projected stage point `f_v^GP`, the reduced-Newton direction `s_v` is the
negative action of the inverse reduced Hessian `H_R(f_v^GP)` on the full gradient.
A unit determinant gives this action as an inverse-unit scalar times the adjugate. -/
@[expose] def reducedNewtonDirection
    [DecidableEq ι]
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (fGP : EuclideanSpace ℝ ι)
    (hHR : IsUnit ((ActiveSet.reducedHessian
      (ActiveSet.active (fun (i : ι) (x : EuclideanSpace ℝ ι) ↦ x i) fGP) (hessianMatrix fGP)).det)) :
    EuclideanSpace ℝ ι :=
  let HR :=
    ActiveSet.reducedHessian (ActiveSet.active (fun (i : ι) (x : EuclideanSpace ℝ ι) ↦ x i) fGP) (hessianMatrix fGP);
  -((((↑(hHR.unit⁻¹) : ℝ) • HR.adjugate).toEuclideanLin) (gradient J fGP))

/-- The reduced-Newton stage updates the projected stage point `f_v^GP` by the
search direction `s_v` and reduced-stage step size `τ_v`, followed by the same
projection `P`. -/
@[expose] def reducedNewtonUpdate
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (τ : ℝ) (fGP s : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  P (fGP + τ • s)

/-- The one-step projected-gradient stage point `f_v^GP` attached to the outer
iterate `f_v`. -/
@[expose] def projectedStage
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  GradientProjection.update P J σ f

/-- An outer update first takes a projected-gradient step and then projects the
correction along the supplied reduced-stage direction `s`. -/
@[expose] def update
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ τ : ℝ) (f s : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  let fGP := projectedStage P J σ f
  reducedNewtonUpdate P τ fGP s

/-- Outer iterates start at `f0` and apply the two-stage update at each index using
the scheduled steps and the supplied reduced-stage direction `s v`. -/
@[expose] def iterates
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => f0
  | v + 1 => update P J (σ v) (τ v) (iterates P J σ τ f0 s v) (s v)

/-- The intermediate projected-gradient stage points `f_v^GP` attached to the
outer GPRN iterates defined from the reduced-direction sequence `s`. -/
@[expose] def projectedStages
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι := fun v ↦
      projectedStage P J (σ v) (iterates P J σ τ f0 s v)

/-- A vector `s` is a reduced-Newton direction at `f_v^GP` if the reduced Hessian
there has unit determinant and `s` equals `-H_R(f_v^GP)⁻¹ gradient J f_v^GP`. -/
def IsReducedNewtonDirection
    [DecidableEq ι]
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (fGP s : EuclideanSpace ℝ ι) :
    Prop :=
  ∃ hHR : IsUnit ((ActiveSet.reducedHessian
      (ActiveSet.active (fun (i : ι) (x : EuclideanSpace ℝ ι) ↦ x i) fGP) (hessianMatrix fGP)).det),
    s = reducedNewtonDirection (ι := ι) J hessianMatrix fGP hHR

/-- A GPRN step from `f` to `next` uses a reduced-Newton direction `s` at the
projected-gradient stage. The projected objective at `τ` is at most its value at
every positive trial step along `s`, and `next` is the projection of the stage
point plus `τ • s`. The comparison does not require `τ` to be positive. -/
@[expose] def IsStep
    [DecidableEq ι]
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℝ) (f s next : EuclideanSpace ℝ ι) :
    Prop :=
  IsReducedNewtonDirection J hessianMatrix (projectedStage P J σ f) s ∧
    IsMinOn
      (LineSearch.profile (J ∘ P) (projectedStage P J σ f) s)
      (Set.Ioi (0 : ℝ))
      τ ∧
    next = reducedNewtonUpdate P τ (projectedStage P J σ f) s

/-- The recursive outer trajectory is a GPRN iterate sequence if each successive
pair satisfies the full step relation with the scheduled step sizes and the
supplied reduced-stage direction at that index. -/
@[expose] def IsIterateSequence
    [DecidableEq ι]
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι) :
    Prop :=
  ∀ v,
    IsStep P J hessianMatrix (σ v) (τ v)
      (iterates P J σ τ f0 s v)
      (s v)
      (iterates P J σ τ f0 s (v + 1))

/-- Each supplied direction `s_v` is a reduced-Newton direction at the
corresponding projected-gradient stage point `f_v^GP`. -/
def IsReducedDirectionSequence
    [DecidableEq ι]
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι) :
    Prop :=
  ∀ v, IsReducedNewtonDirection J hessianMatrix (projectedStages P J σ τ f0 s v) (s v)

/-- At each outer stage `v`, the projected objective profile along `s_v` from
`f_v^GP` has value at `τ v` at most its value at every positive trial step. The
selected step `τ v` need not be positive. -/
def IsExactReducedLineSearch
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι) :
    Prop :=
  ∀ v,
    IsMinOn
      (LineSearch.profile (J ∘ P)
        (projectedStages P J σ τ f0 s v)
        (s v))
      (Set.Ioi (0 : ℝ))
      (τ v)

/-- `reducedNewtonDirection` is the explicit reduced-Hessian formula
`-H_R(f_v^GP)⁻¹ gradient J f_v^GP` under a nonsingularity witness for
`H_R(f_v^GP)`. -/
@[simp] theorem reducedNewtonDirection_eq
    [DecidableEq ι]
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (fGP : EuclideanSpace ℝ ι)
    (hHR : IsUnit ((ActiveSet.reducedHessian
      (ActiveSet.active (fun (i : ι) (x : EuclideanSpace ℝ ι) ↦ x i) fGP) (hessianMatrix fGP)).det)) :
    reducedNewtonDirection (ι := ι) J hessianMatrix fGP hHR =
      -((ActiveSet.reducedHessian (ActiveSet.active (fun (i : ι) (x : EuclideanSpace ℝ ι) ↦ x i) fGP)
            (hessianMatrix fGP))⁻¹).toEuclideanLin
          (gradient J fGP) := by
  let HR :=
    ActiveSet.reducedHessian (ActiveSet.active (fun (i : ι) (x : EuclideanSpace ℝ ι) ↦ x i) fGP) (hessianMatrix fGP)
  calc
    reducedNewtonDirection (ι := ι) J hessianMatrix fGP hHR =
      -((((↑(hHR.unit⁻¹) : ℝ) • HR.adjugate).toEuclideanLin) (gradient J fGP)) := by
        rfl
    _ = -((HR⁻¹).toEuclideanLin (gradient J fGP)) := by
        rw [Matrix.nonsing_inv_apply HR hHR]

/-- The direction constructed using a unit determinant of the reduced Hessian
satisfies the reduced-Newton direction predicate at that stage point. -/
theorem isReducedNewtonDirection_reducedNewtonDirection
    [DecidableEq ι]
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (fGP : EuclideanSpace ℝ ι)
    (hHR : IsUnit ((ActiveSet.reducedHessian
      (ActiveSet.active (fun (i : ι) (x : EuclideanSpace ℝ ι) ↦ x i) fGP) (hessianMatrix fGP)).det)) :
    IsReducedNewtonDirection J hessianMatrix fGP
      (reducedNewtonDirection (ι := ι) J hessianMatrix fGP hHR) :=
  ⟨hHR, rfl⟩

/-- The one-step projected stage point is the projected-gradient update from
the current outer iterate `f_v`. -/
@[simp] theorem projectedStage_eq
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ ι) :
    projectedStage P J σ f = GradientProjection.update P J σ f := rfl

/-- The zeroth GPRN iterate is the initial guess `f0`. -/
@[simp] theorem iterates_zero
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι) :
    iterates P J σ τ f0 s 0 = f0 := rfl

/-- The successor GPRN iterate is obtained by one outer update from the current
iterate. -/
@[simp] theorem iterates_succ
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι)
    (v : ℕ) :
    iterates P J σ τ f0 s (v + 1) =
      update P J (σ v) (τ v) (iterates P J σ τ f0 s v) (s v) := rfl

/-- The intermediate projected stage point at index `v` is obtained by applying
the projected-gradient stage to the current outer iterate `f_v`. -/
@[simp] theorem projectedStages_apply
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι)
    (v : ℕ) :
    projectedStages P J σ τ f0 s v =
      projectedStage P J (σ v) (iterates P J σ τ f0 s v) := rfl

/-- The successor iterate decomposes into the projected-gradient stage point
followed by the supplied reduced-stage correction. -/
theorem iterates_succ_eq_reducedNewtonUpdate
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι)
    (v : ℕ) :
    iterates P J σ τ f0 s (v + 1) =
      reducedNewtonUpdate
        P
        (τ v)
        (projectedStages P J σ τ f0 s v)
        (s v) := rfl

namespace IsStep

variable [DecidableEq ι]

/-- A GPRN step supplies a reduced-Newton direction at its projected-gradient stage. -/
theorem direction
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℝ) (f s next : EuclideanSpace ℝ ι)
    (h : IsStep P J hessianMatrix σ τ f s next) :
    IsReducedNewtonDirection J hessianMatrix (projectedStage P J σ f) s :=
  h.1

/-- In a GPRN step, the projected objective at the selected reduced-stage step is
bounded above by its value at every positive trial step along the reduced direction. -/
theorem exactLineSearch
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℝ) (f s next : EuclideanSpace ℝ ι)
    (h : IsStep P J hessianMatrix σ τ f s next) :
    IsMinOn
      (LineSearch.profile (J ∘ P) (projectedStage P J σ f) s)
      (Set.Ioi (0 : ℝ))
      τ :=
  h.2.1

/-- In a GPRN step, the successor is obtained by projecting the stage point plus
the reduced-stage step size times the reduced direction. -/
theorem next_eq
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℝ) (f s next : EuclideanSpace ℝ ι)
    (h : IsStep P J hessianMatrix σ τ f s next) :
    next = reducedNewtonUpdate P τ (projectedStage P J σ f) s :=
  h.2.2

end IsStep

/-- A GPRN step is equivalent to reduced-direction admissibility, projected
objective comparison with all positive trial steps, and the projected successor formula. -/
theorem isStep_iff
    [DecidableEq ι]
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℝ) (f s next : EuclideanSpace ℝ ι) :
    IsStep P J hessianMatrix σ τ f s next ↔
      IsReducedNewtonDirection J hessianMatrix (projectedStage P J σ f) s ∧
        IsMinOn
          (LineSearch.profile (J ∘ P) (projectedStage P J σ f) s)
          (Set.Ioi (0 : ℝ))
          τ ∧
        next = reducedNewtonUpdate P τ (projectedStage P J σ f) s := Iff.rfl

/-- The recursive trajectory satisfies the GPRN step relation at every index
exactly when each supplied direction is a reduced-Newton direction and each selected
reduced-stage step satisfies the exact line-search comparison. -/
theorem isIterateSequence_iff
    [DecidableEq ι]
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι) :
    IsIterateSequence P J hessianMatrix σ τ f0 s ↔
      IsReducedDirectionSequence P J hessianMatrix σ τ f0 s ∧
        IsExactReducedLineSearch P J σ τ f0 s := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v
      exact IsStep.direction P J hessianMatrix (σ v) (τ v)
        (iterates P J σ τ f0 s v) (s v) (iterates P J σ τ f0 s (v + 1)) (h v)
    · intro v
      exact IsStep.exactLineSearch P J hessianMatrix (σ v) (τ v)
        (iterates P J σ τ f0 s v) (s v) (iterates P J σ τ f0 s (v + 1)) (h v)
  · rintro ⟨hDirections, hLineSearch⟩ v
    refine ⟨hDirections v, hLineSearch v, ?_⟩
    exact iterates_succ_eq_reducedNewtonUpdate P J σ τ f0 s v

namespace IsIterateSequence

variable [DecidableEq ι]

/-- A GPRN iterate sequence has a reduced-Newton direction at every
projected-gradient stage. -/
theorem isReducedDirectionSequence
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι)
    (h : IsIterateSequence P J hessianMatrix σ τ f0 s) :
    IsReducedDirectionSequence P J hessianMatrix σ τ f0 s :=
  (isIterateSequence_iff P J hessianMatrix σ τ f0 s).mp h |>.1

/-- A GPRN iterate sequence satisfies the projected objective comparison against
every positive trial step at each reduced stage. -/
theorem isExactReducedLineSearch
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι)
    (h : IsIterateSequence P J hessianMatrix σ τ f0 s) :
    IsExactReducedLineSearch P J σ τ f0 s :=
  (isIterateSequence_iff P J hessianMatrix σ τ f0 s).mp h |>.2

end IsIterateSequence

/-- The direction sequence is admissible exactly when each direction is a
reduced-Newton direction at the corresponding projected-gradient stage point. -/
theorem isReducedDirectionSequence_iff
    [DecidableEq ι]
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (hessianMatrix : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι) :
    IsReducedDirectionSequence P J hessianMatrix σ τ f0 s ↔
      ∀ v,
        IsReducedNewtonDirection J hessianMatrix
          (projectedStages P J σ τ f0 s v)
          (s v) := Iff.rfl

/-- Exact reduced-stage line search holds exactly when, at every stage, the
projected objective profile at the selected step is bounded above by all its
values at positive trial steps. -/
theorem isExactReducedLineSearch_iff
    (P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ ι → ℝ)
    (σ τ : ℕ → ℝ) (f0 : EuclideanSpace ℝ ι)
    (s : ℕ → EuclideanSpace ℝ ι) :
    IsExactReducedLineSearch P J σ τ f0 s ↔
      ∀ v,
        IsMinOn
          (LineSearch.profile (J ∘ P)
            (projectedStages P J σ τ f0 s v)
            (s v))
          (Set.Ioi (0 : ℝ))
          (τ v) := Iff.rfl

end GPRN
