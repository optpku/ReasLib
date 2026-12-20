/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.MixedConstraint
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr

/-!
# Watchdog merit for mixed constraints

The weighted ℓ¹ merit adds to the objective the weighted absolute equality
residuals and negative parts of the inequality values. Its local model uses a
quadratic objective and affine constraint approximations. The watchdog test
selects a reference iterate of least merit among indices `1` through `k` and
compares the next trial merit with the reference merit reduced by a fraction of
the model-predicted decrease at that reference.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ReasLib.Optimization.Constraints.MixedConstraintProblem

variable {n m : ℕ}

/-- The absolute violation of constraint `i` at `x` is the magnitude of its signed violation. -/
def violationAbs (problem : MixedConstraintProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  |problem.constraintViolation x i|

/-- Equality constraints contribute the absolute value of the constraint, and inequality
constraints contribute the absolute value of its minimum with zero. -/
theorem violationAbs_eq (problem : MixedConstraintProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    problem.violationAbs x i =
      if i.1 < problem.eqCount then
        |problem.constraint i x|
      else
        |min (0 : ℝ) (problem.constraint i x)| := by
  by_cases hi : i.1 < problem.eqCount
  · simp [violationAbs, constraintViolation_eq, PiLp.toLp_apply, hi]
  · simp [violationAbs, constraintViolation_eq, PiLp.toLp_apply, hi, min_comm]

/-- The affine model of constraint `i` at `xk`, evaluated at `x`, is the constraint value at
`xk` plus the dot product of the displacement with the constraint gradient at `xk`. -/
def linearizedConstraint (problem : MixedConstraintProblem n m)
    (xk x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  problem.constraint i xk +
    dotProduct (x - xk) (gradient (F := EuclideanSpace ℝ (Fin n)) (problem.constraint i) xk)

/-- The affine constraint model evaluates to the base constraint value plus its gradient term. -/
theorem linearizedConstraint_eq (problem : MixedConstraintProblem n m)
    (xk x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    problem.linearizedConstraint xk x i =
      problem.constraint i xk +
        dotProduct (x - xk) (gradient (F := EuclideanSpace ℝ (Fin n)) (problem.constraint i) xk) :=
  rfl

/-- The absolute violation of the affine constraint model takes the absolute value of the
modeled equality value or of the modeled inequality value clipped at zero. -/
def linearizedViolationAbs (problem : MixedConstraintProblem n m)
    (xk x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  if i.1 < problem.eqCount then
    |problem.linearizedConstraint xk x i|
  else
    |min (0 : ℝ) (problem.linearizedConstraint xk x i)|

/-- The linearized absolute violation evaluates by the equality cutoff applied to the affine
constraint value. -/
theorem linearizedViolationAbs_eq (problem : MixedConstraintProblem n m)
    (xk x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    problem.linearizedViolationAbs xk x i =
      if i.1 < problem.eqCount then
        |problem.linearizedConstraint xk x i|
      else
        |min (0 : ℝ) (problem.linearizedConstraint xk x i)| :=
  rfl

/-- The weighted ℓ¹ merit function adds to the objective the sum of the absolute constraint
violations weighted by the corresponding entries of `σ`. -/
def weightedL1Merit (problem : MixedConstraintProblem n m)
    (σ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ problem.objective x + ∑ i : Fin m, σ i * problem.violationAbs x i

/-- The weighted ℓ¹ merit at `x` is the objective value plus the weighted absolute violations
at `x`. -/
@[simp] theorem weightedL1Merit_apply (problem : MixedConstraintProblem n m)
    (σ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    problem.weightedL1Merit σ x =
      problem.objective x + ∑ i : Fin m, σ i * problem.violationAbs x i :=
  rfl

/-- The watchdog merit model adds the weighted absolute violations of the affine constraints
to the quadratic objective model at `xk` with matrix `Bk`. -/
def watchdogModel (problem : MixedConstraintProblem n m)
    (σ : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n))
    (Bk : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦
    problem.objective xk +
      dotProduct (x - xk) (gradient (F := EuclideanSpace ℝ (Fin n)) problem.objective xk) +
      (1 / 2 : ℝ) * dotProduct (x - xk) (Bk.mulVec (x - xk)) +
      ∑ i : Fin m, σ i * problem.linearizedViolationAbs xk x i

/-- The watchdog model at `x` consists of the base objective value, the gradient term,
the quadratic term with matrix `Bk`, and the weighted linearized violations. -/
@[simp] theorem watchdogModel_apply (problem : MixedConstraintProblem n m)
    (xk : EuclideanSpace ℝ (Fin n)) (Bk : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    problem.watchdogModel σ xk Bk x =
      problem.objective xk +
        dotProduct (x - xk) (gradient (F := EuclideanSpace ℝ (Fin n)) problem.objective xk) +
        (1 / 2 : ℝ) * dotProduct (x - xk) (Bk.mulVec (x - xk)) +
        ∑ i : Fin m, σ i * problem.linearizedViolationAbs xk x i :=
  rfl

/-- An index `l` is a best watchdog index through iteration `k` if it belongs to `[1, k]`
and minimizes the weighted ℓ¹ merit along the iterates on that interval. -/
def IsWatchdogBestIndex (problem : MixedConstraintProblem n m)
    (σ : EuclideanSpace ℝ (Fin m)) (iterate : ℕ → EuclideanSpace ℝ (Fin n))
    (l k : ℕ) : Prop :=
  l ∈ Set.Icc 1 k ∧ IsMinOn (fun i ↦ problem.weightedL1Merit σ (iterate i)) (Set.Icc 1 k) l

/-- A best watchdog index lies between `1` and `k` and has merit at most that of every
iterate with index between `1` and `k`. -/
theorem isWatchdogBestIndex_iff (problem : MixedConstraintProblem n m)
    (σ : EuclideanSpace ℝ (Fin m)) (iterate : ℕ → EuclideanSpace ℝ (Fin n))
    (l k : ℕ) :
    problem.IsWatchdogBestIndex σ iterate l k ↔
      l ≤ k ∧ 1 ≤ l ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k →
          problem.weightedL1Merit σ (iterate l) ≤ problem.weightedL1Merit σ (iterate i) := by
  rw [IsWatchdogBestIndex, isMinOn_iff]
  constructor
  · rintro ⟨hl, hmin⟩
    obtain ⟨hl₁, hl₂⟩ := Set.mem_Icc.mp hl
    exact ⟨hl₂, hl₁, fun i hi₁ hi₂ ↦ hmin i (Set.mem_Icc.mpr ⟨hi₁, hi₂⟩)⟩
  · rintro ⟨hl₂, hl₁, hmin⟩
    refine ⟨Set.mem_Icc.mpr ⟨hl₁, hl₂⟩, ?_⟩
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := Set.mem_Icc.mp hi
    exact hmin i hi₁ hi₂

/-- The watchdog reduction inequality bounds the merit at iterate `k + 1` by the merit at
iterate `l` minus `β` times the reduction predicted by the model at `l` for iterate `l + 1`. -/
def watchdogReductionIneq (problem : MixedConstraintProblem n m)
    (σ : EuclideanSpace ℝ (Fin m)) (β : ℝ) (iterate : ℕ → EuclideanSpace ℝ (Fin n))
    (hessianApprox : ℕ → Matrix (Fin n) (Fin n) ℝ) (l k : ℕ) : Prop :=
  problem.weightedL1Merit σ (iterate (k + 1)) ≤
    problem.weightedL1Merit σ (iterate l) -
      β * (problem.weightedL1Merit σ (iterate l) -
        problem.watchdogModel σ (iterate l) (hessianApprox l) (iterate (l + 1)))

/-- The watchdog reduction inequality is the comparison of the trial merit with the merit at
`l` discounted by the scaled model reduction for the step from `l` to `l + 1`. -/
theorem watchdogReductionIneq_iff (problem : MixedConstraintProblem n m)
    (σ : EuclideanSpace ℝ (Fin m)) (β : ℝ) (iterate : ℕ → EuclideanSpace ℝ (Fin n))
    (hessianApprox : ℕ → Matrix (Fin n) (Fin n) ℝ) (l k : ℕ) :
    problem.watchdogReductionIneq σ β iterate hessianApprox l k ↔
      problem.weightedL1Merit σ (iterate (k + 1)) ≤
        problem.weightedL1Merit σ (iterate l) -
          β * (problem.weightedL1Merit σ (iterate l) -
            problem.watchdogModel σ (iterate l) (hessianApprox l) (iterate (l + 1))) :=
  Iff.rfl

/-- Iterate `k + 1` gives sufficient watchdog reduction when `β ∈ (0, 1/2)`, `l` is a best
watchdog index through `k`, and the watchdog reduction inequality holds. -/
def IsWatchdogSufficientReduction (problem : MixedConstraintProblem n m)
    (σ : EuclideanSpace ℝ (Fin m)) (β : ℝ) (iterate : ℕ → EuclideanSpace ℝ (Fin n))
    (hessianApprox : ℕ → Matrix (Fin n) (Fin n) ℝ) (l k : ℕ) : Prop :=
  β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    problem.IsWatchdogBestIndex σ iterate l k ∧
      problem.watchdogReductionIneq σ β iterate hessianApprox l k

/-- Sufficient watchdog reduction is equivalent to the open interval condition on `β`,
the best-index condition, and the expanded merit comparison. -/
theorem isWatchdogSufficientReduction_iff (problem : MixedConstraintProblem n m)
    (σ : EuclideanSpace ℝ (Fin m)) (β : ℝ) (iterate : ℕ → EuclideanSpace ℝ (Fin n))
    (hessianApprox : ℕ → Matrix (Fin n) (Fin n) ℝ) (l k : ℕ) :
    problem.IsWatchdogSufficientReduction σ β iterate hessianApprox l k ↔
      β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        problem.IsWatchdogBestIndex σ iterate l k ∧
          problem.weightedL1Merit σ (iterate (k + 1)) ≤
            problem.weightedL1Merit σ (iterate l) -
              β * (problem.weightedL1Merit σ (iterate l) -
                problem.watchdogModel σ (iterate l) (hessianApprox l) (iterate (l + 1))) :=
  Iff.rfl

end ReasLib.Optimization.Constraints.MixedConstraintProblem
