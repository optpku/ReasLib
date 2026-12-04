/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.EuclideanKKT
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximizing a shifted quadratic on a capped disk

The objective `(x + 1)² + (y + 1)²` is maximized over the disk
`x² + y² ≤ 2` intersected with the half-plane `y ≤ 1`. The module
writes the KKT conditions for minimizing the negative objective and
verifies them at `(1, 1)` with disk multiplier `2` and cap multiplier
`0`. A separate objective bound proves global maximality at that point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 8.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.CappedDisk

/-- The objective `(x, y) ↦ (x + 1)^2 + (y + 1)^2`. -/
def objective : ℝ × ℝ → ℝ
  | (x, y) => (x + 1) ^ (2 : ℕ) + (y + 1) ^ (2 : ℕ)

/-- The problem of minimizing the negated objective subject to the inequality constraints
`2 - x^2 - y^2 ≥ 0` and `1 - y ≥ 0`. -/
def problem :
    IndexedConstraintProblem (Fin 2) (Fin 2 → ℝ) (∅ : Set (Fin 2)) Set.univ where
  objective x := -objective (x 0, x 1)
  constraint i x :=
    if i = 0 then
      2 - x 0 ^ (2 : ℕ) - x 1 ^ (2 : ℕ)
    else
      1 - x 1
  cover := by
    simp
  disjoint := by
    simp

/-- The constraint at index zero is the disk residual `2 - x 0 ^ 2 - x 1 ^ 2`. -/
@[simp] theorem constraint_zero (x : Fin 2 → ℝ) :
    problem.constraint 0 x =
      2 - x 0 ^ (2 : ℕ) - x 1 ^ (2 : ℕ) := by
  simp [problem]

/-- The constraint at index one is the cap residual `1 - x 1`. -/
@[simp] theorem constraint_one (x : Fin 2 → ℝ) :
    problem.constraint 1 x = 1 - x 1 := by
  simp [problem]

/-- The feasible set cut out by `x^2 + y^2 ≤ 2` and `1 - y ≥ 0`. -/
def feasibleSet : Set (ℝ × ℝ) :=
  {p | p.1 ^ (2 : ℕ) + p.2 ^ (2 : ℕ) ≤ 2 ∧ 1 - p.2 ≥ 0}

/-- The coordinate vector of a pair is feasible for the indexed problem exactly when
the pair satisfies the disk and cap inequalities. -/
theorem mem_problem_iff (p : ℝ × ℝ) :
    ![p.1, p.2] ∈ problem.toMinimizationProblem.feasibleSet ↔
      p ∈ feasibleSet := by
  -- Unfold the owner feasibility conditions and rewrite the two inequality constraints explicitly.
  constructor
  · intro hp
    rcases (problem.mem_feasibleSet_iff ![p.1, p.2]).1 hp with ⟨_, hineq⟩
    refine ⟨?_, ?_⟩
    · have hdisk : 0 ≤ problem.constraint 0 ![p.1, p.2] :=
        hineq 0 (by simp)
      simp only [constraint_zero] at hdisk
      have hdisk' : 0 ≤ 2 - p.1 ^ (2 : ℕ) - p.2 ^ (2 : ℕ) := by
        simpa using hdisk
      nlinarith
    · have hcap : 0 ≤ problem.constraint 1 ![p.1, p.2] :=
        hineq 1 (by simp)
      simpa [constraint_one] using hcap
  · rintro ⟨hdisk, hcap⟩
    refine (problem.mem_feasibleSet_iff ![p.1, p.2]).2 ?_
    refine ⟨by simp, ?_⟩
    intro i hi
    fin_cases i
    · have hdisk' : 0 ≤ 2 - p.1 ^ (2 : ℕ) - p.2 ^ (2 : ℕ) := by
        nlinarith
      simpa using hdisk'
    · simpa [constraint_one] using hcap

/-- The derivative of the shifted square of the first coordinate at `(x, y)`
sends a direction `z` to `2 * (x + 1) * z 0`. -/
private lemma fderiv_first_shifted_square (x y : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 + 1) ^ (2 : ℕ)) (WithLp.toLp 2 ![x, y]) z =
      2 * (x + 1) * z 0 := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have h0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 ↦ ℝ) (f := p) 0).differentiableAt
  have h0c : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 + 1) p := h0.add_const 1
  have hs :
      ((2 : ℕ) • ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 + 1) p) ^ (1 : ℕ) : ℝ) = 2 * (x + 1) := by
    simp [p]
    ring
  calc
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 + 1) ^ (2 : ℕ)) p z
        = ((((2 : ℕ) • ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 + 1) p) ^ (1 : ℕ)) : ℝ) •
            fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 + 1) p) z := by
            exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L z) (fderiv_pow 2 h0c)
    _ = ((2 * (x + 1)) • fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 + 1) p) z := by
            rw [hs]
    _ = ((2 * (x + 1)) • fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p) z := by
            rw [fderiv_add_const 1]
    _ = ((2 * (x + 1)) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0) z := by
            rw [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2)
              (E := fun _ : Fin 2 ↦ ℝ) (f := p) 0).fderiv]
    _ = 2 * (x + 1) * z 0 := by
            simp [PiLp.proj_apply, mul_comm, mul_assoc]

/-- The derivative of the shifted square of the second coordinate at `(x, y)`
sends a direction `z` to `2 * (y + 1) * z 1`. -/
private lemma fderiv_second_shifted_square (x y : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1 + 1) ^ (2 : ℕ)) (WithLp.toLp 2 ![x, y]) z =
      2 * (y + 1) * z 1 := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 ↦ ℝ) (f := p) 1).differentiableAt
  have h1c : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 + 1) p := h1.add_const 1
  have hs :
      ((2 : ℕ) • ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 + 1) p) ^ (1 : ℕ) : ℝ) = 2 * (y + 1) := by
    simp [p]
    ring
  calc
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1 + 1) ^ (2 : ℕ)) p z
        = ((((2 : ℕ) • ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 + 1) p) ^ (1 : ℕ)) : ℝ) •
            fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 + 1) p) z := by
            exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L z) (fderiv_pow 2 h1c)
    _ = ((2 * (y + 1)) • fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 + 1) p) z := by
            rw [hs]
    _ = ((2 * (y + 1)) • fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p) z := by
            rw [fderiv_add_const 1]
    _ = ((2 * (y + 1)) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1) z := by
            rw [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2)
              (E := fun _ : Fin 2 ↦ ℝ) (f := p) 1).fderiv]
    _ = 2 * (y + 1) * z 1 := by
            simp [PiLp.proj_apply, mul_comm, mul_assoc]

/-- The derivative of the square of the first coordinate at `(x, y)`
sends a direction `z` to `2 * x * z 0`. -/
private lemma fderiv_first_square (x y : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ (2 : ℕ)) (WithLp.toLp 2 ![x, y]) z =
      2 * x * z 0 := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have h0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 ↦ ℝ) (f := p) 0).differentiableAt
  have hs : ((2 : ℕ) • ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p) ^ (1 : ℕ) : ℝ) = 2 * x := by
    simp [p]
  calc
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ (2 : ℕ)) p z
        = ((((2 : ℕ) • ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p) ^ (1 : ℕ)) : ℝ) •
            fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p) z := by
            exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L z) (fderiv_pow 2 h0)
    _ = ((2 * x) • fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p) z := by
            rw [hs]
    _ = ((2 * x) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0) z := by
            rw [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2)
              (E := fun _ : Fin 2 ↦ ℝ) (f := p) 0).fderiv]
    _ = 2 * x * z 0 := by
            simp [PiLp.proj_apply, mul_comm, mul_assoc]

/-- The derivative of the square of the second coordinate at `(x, y)`
sends a direction `z` to `2 * y * z 1`. -/
private lemma fderiv_second_square (x y : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 ^ (2 : ℕ)) (WithLp.toLp 2 ![x, y]) z =
      2 * y * z 1 := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 ↦ ℝ) (f := p) 1).differentiableAt
  have hs : ((2 : ℕ) • ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p) ^ (1 : ℕ) : ℝ) = 2 * y := by
    simp [p]
  calc
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 ^ (2 : ℕ)) p z
        = ((((2 : ℕ) • ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p) ^ (1 : ℕ)) : ℝ) •
            fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p) z := by
            exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L z) (fderiv_pow 2 h1)
    _ = ((2 * y) • fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p) z := by
            rw [hs]
    _ = ((2 * y) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1) z := by
            rw [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2)
              (E := fun _ : Fin 2 ↦ ℝ) (f := p) 1).fderiv]
    _ = 2 * y * z 1 := by
            simp [PiLp.proj_apply, mul_comm, mul_assoc]

/-- The Euclidean gradient of the negated objective is the
vector `(-2(x+1), -2(y+1))`. -/
lemma objective_gradient (x y : ℝ) :
    gradient problem.euclideanObjective (WithLp.toLp 2 ![x, y]) =
      WithLp.toLp 2 ![-2 * (x + 1), -2 * (y + 1)] := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have h0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 ↦ ℝ) (f := p) 0).differentiableAt
  have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 ↦ ℝ) (f := p) 1).differentiableAt
  have hsq0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 + 1) ^ (2 : ℕ)) p :=
    (h0.add_const 1).pow 2
  have hsq1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1 + 1) ^ (2 : ℕ)) p :=
    (h1.add_const 1).pow 2
  -- Identify the transported objective with the explicit quadratic and compute its gradient
  -- through the Fréchet derivative on arbitrary test directions.
  apply ext_inner_left ℝ
  intro z
  calc
    inner ℝ z (gradient problem.euclideanObjective p)
        = fderiv ℝ problem.euclideanObjective p z := by
            simp [inner_gradient_right]
    _ = -((2 * (x + 1) * z 0) + (2 * (y + 1) * z 1)) := by
          -- Expand the owner objective into the explicit shifted squares,
          -- then differentiate termwise.
          change
            (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ -((q 0 + 1) ^ (2 : ℕ) + (q 1 + 1) ^ (2 : ℕ))) p) z =
              -((2 * (x + 1) * z 0) + (2 * (y + 1) * z 1))
          rw [fderiv_fun_neg]
          change
            (-(fderiv ℝ ((fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 + 1) ^ (2 : ℕ)) +
              fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1 + 1) ^ (2 : ℕ)) p) z) =
              -((2 * (x + 1) * z 0) + (2 * (y + 1) * z 1))
          rw [fderiv_add hsq0 hsq1]
          rw [add_apply]
          rw [fderiv_first_shifted_square x y z,
            fderiv_second_shifted_square x y z]
    _ = inner ℝ z (WithLp.toLp 2 ![-2 * (x + 1), -2 * (y + 1)]) := by
          simp [PiLp.inner_apply, Fin.sum_univ_two]
          ring

/-- The Euclidean gradient of the disk constraint
`2 - x^2 - y^2` is `(-2x, -2y)`. -/
lemma disk_constraint_gradient (x y : ℝ) :
    gradient (problem.euclideanConstraint 0) (WithLp.toLp 2 ![x, y]) =
      WithLp.toLp 2 ![-2 * x, -2 * y] := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have h0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 ↦ ℝ) (f := p) 0).differentiableAt
  have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 ↦ ℝ) (f := p) 1).differentiableAt
  have hsq0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ (2 : ℕ)) p := h0.pow 2
  have hsq1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 ^ (2 : ℕ)) p := h1.pow 2
  have hconstraint_eq :
      problem.euclideanConstraint 0 =
        fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 - (q 0 ^ (2 : ℕ) + q 1 ^ (2 : ℕ)) := by
    ext q
    simp [constraint_zero]
    ring
  -- Rewrite the owner constraint to the explicit quadratic and compute its derivative
  -- against arbitrary directions.
  apply ext_inner_left ℝ
  intro z
  calc
    inner ℝ z (gradient (problem.euclideanConstraint 0) p)
        = fderiv ℝ (problem.euclideanConstraint 0) p z := by
            simp [inner_gradient_right]
    _ = -((2 * x * z 0) + (2 * y * z 1)) := by
          rw [hconstraint_eq]
          rw [fderiv_const_sub]
          change
            (-(fderiv ℝ ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ (2 : ℕ)) +
              fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 ^ (2 : ℕ)) p) z) =
              -((2 * x * z 0) + (2 * y * z 1))
          rw [fderiv_add hsq0 hsq1]
          rw [add_apply]
          rw [fderiv_first_square x y z,
            fderiv_second_square x y z]
    _ = inner ℝ z (WithLp.toLp 2 ![-2 * x, -2 * y]) := by
          simp [PiLp.inner_apply, Fin.sum_univ_two]
          ring

/-- The Euclidean gradient of the cap constraint `1 - y` is
`(0, -1)`. -/
lemma cap_constraint_gradient (x y : ℝ) :
    gradient (problem.euclideanConstraint 1) (WithLp.toLp 2 ![x, y]) =
      WithLp.toLp 2 ![0, -1] := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  -- The cap constraint is affine, so the derivative is just the negative second projection.
  apply ext_inner_left ℝ
  intro z
  calc
    inner ℝ z (gradient (problem.euclideanConstraint 1) p)
        = fderiv ℝ (problem.euclideanConstraint 1) p z := by
            simp [inner_gradient_right]
    _ = -(z 1) := by
          change (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ 1 - q 1) p) z = -(z 1)
          rw [fderiv_const_sub]
          rw [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2)
            (E := fun _ : Fin 2 ↦ ℝ) (f := p) 1).fderiv]
          simp [PiLp.proj_apply]
    _ = inner ℝ z (WithLp.toLp 2 ![0, -1]) := by
          simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- The Euclidean Lagrangian gradient vanishes exactly when both scalar stationarity
equations hold for the disk multiplier `lam` and the cap multiplier `mu`. -/
lemma stationarity_iff (x y lam mu : ℝ) :
    gradient (problem.euclideanLagrangian ![lam, mu])
        (WithLp.toLp 2 ![x, y]) = 0 ↔
      (2 * (x + 1) - 2 * lam * x = 0) ∧
        (2 * (y + 1) - 2 * lam * y - mu = 0) := by
  have h0 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ q 0) ![x, y] := differentiableAt_apply 0 ![x, y]
  have h1 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ q 1) ![x, y] := differentiableAt_apply 1 ![x, y]
  have h_objective : DifferentiableAt ℝ problem.objective ![x, y] := by
    -- The owner objective is the negative of a quadratic polynomial in the two coordinates.
    change DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -((q 0 + 1) ^ (2 : ℕ) + (q 1 + 1) ^ (2 : ℕ))) ![x, y]
    exact (((h0.add_const 1).pow 2).add ((h1.add_const 1).pow 2)).neg
  have h_constraints : problem.HasDifferentiableConstraintsAt ![x, y] := by
    intro i
    fin_cases i
    · -- The disk constraint is a quadratic polynomial in the two coordinates.
      have hneg :
          DifferentiableAt ℝ
            (fun q : Fin 2 → ℝ ↦ -(q 0 ^ (2 : ℕ)) + -(q 1 ^ (2 : ℕ))) ![x, y] :=
        (h0.pow 2).neg.add (h1.pow 2).neg
      simpa [problem, sub_eq_add_neg, add_assoc] using
        (differentiableAt_const 2).add hneg
    · -- The cap constraint is affine in the second coordinate.
      change DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ 1 - q 1) ![x, y]
      exact (differentiableAt_const 1).sub h1
  constructor
  · intro hstationary
    -- Rewrite the owner stationarity vector into the explicit objective and constraint gradients.
    rw [problem.gradient_euclideanLagrangian
      ![x, y] ![lam, mu] h_objective h_constraints,
      objective_gradient,
      Fin.sum_univ_two] at hstationary
    rw [disk_constraint_gradient,
      cap_constraint_gradient] at hstationary
    refine ⟨?_, ?_⟩
    · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hstationary
      simp at hcoord
      linarith
    · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hstationary
      simp at hcoord
      linarith
  · rintro ⟨hx, hy⟩
    -- Conversely, the two scalar equations kill the two coordinates of the stationarity vector.
    rw [problem.gradient_euclideanLagrangian
      ![x, y] ![lam, mu] h_objective h_constraints,
      objective_gradient,
      Fin.sum_univ_two]
    rw [disk_constraint_gradient,
      cap_constraint_gradient]
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    · simp
      nlinarith [hx]
    · simp
      nlinarith [hy]

/-- The candidate maximizer `(1, 1)` of the shifted-square objective on the capped disk. -/
def solution : ℝ × ℝ :=
  (1, 1)

/-- The KKT multiplier pair at `(1, 1)` has disk multiplier `2` and cap multiplier `0`. -/
def multiplier : ℝ × ℝ :=
  (2, 0)

/-- The KKT conditions for minimizing the negated objective over the capped disk are
equivalent to the scalar system of
`λ ≥ 0`, `μ ≥ 0`, primal feasibility, stationarity
`2 * (x + 1) - 2 * λ * x = 0`, `2 * (y + 1) - 2 * λ * y - μ = 0`,
and complementary slackness for `2 - x^2 - y^2` and `1 - y`. -/
theorem isKKTPoint_iff (x y lam mu : ℝ) :
    problem.IsEuclideanKKTPoint
      (WithLp.toLp 2 ![x, y])
      ![lam, mu] ↔
      x ^ (2 : ℕ) + y ^ (2 : ℕ) ≤ 2 ∧
        1 - y ≥ 0 ∧
        lam ≥ 0 ∧
        mu ≥ 0 ∧
        (2 * (x + 1) - 2 * lam * x = 0) ∧
        (2 * (y + 1) - 2 * lam * y - mu = 0) ∧
        lam * (2 - x ^ (2 : ℕ) - y ^ (2 : ℕ)) = 0 ∧
        mu * (1 - y) = 0 := by
  rw [problem.isEuclideanKKTPoint_iff]
  constructor
  · rintro ⟨hfeasible, hdual, hstationary, hslack⟩
    have hmem := (mem_problem_iff (x, y)).1 hfeasible
    have hcoords := (stationarity_iff x y lam mu).1 hstationary
    refine ⟨hmem.1, hmem.2, hdual 0 (Set.mem_univ _), hdual 1 (Set.mem_univ _),
      hcoords.1, hcoords.2, ?_, ?_⟩
    · simpa using hslack 0 (Set.mem_univ _)
    · simpa using hslack 1 (Set.mem_univ _)
  · rintro ⟨hdisk, hcap, hlam, hmu, hx, hy, hslackDisk, hslackCap⟩
    refine ⟨(mem_problem_iff (x, y)).2 ⟨hdisk, hcap⟩, ?_,
      (stationarity_iff x y lam mu).2 ⟨hx, hy⟩, ?_⟩
    · intro i hi
      fin_cases i
      · simpa using hlam
      · simpa using hmu
    · intro i hi
      fin_cases i
      · simpa using hslackDisk
      · simpa using hslackCap

/-- The point `(1, 1)` with disk and cap multipliers `(2, 0)` satisfies the KKT
conditions for the capped-disk minimization problem. -/
theorem solution_satisfiesKKT :
    problem.IsEuclideanKKTPoint
      (WithLp.toLp 2 ![solution.1, solution.2])
      ![multiplier.1, multiplier.2] := by
  -- Plug the candidate primal point and multipliers into the scalar KKT system.
  have hkkt :=
    (isKKTPoint_iff 1 1 2 0).2
      (by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num)
  simpa [solution, multiplier] using hkkt

/-- Every feasible point satisfies the global objective bound
coming from the disk constraint and the inequality `x + y ≤ 2`. -/
private lemma objective_le_solution_of_mem_feasibleSet {p : ℝ × ℝ}
    (hp : p ∈ feasibleSet) :
    objective p ≤ objective solution := by
  rcases hp with ⟨hdisk, _⟩
  have hxy : p.1 + p.2 ≤ 2 := by
    -- Combine the disk bound with the squared distance from `(1, 1)`.
    nlinarith [sq_nonneg (p.1 - 1), sq_nonneg (p.2 - 1)]
  have hsolution : objective solution = 8 := by
    norm_num [objective, solution]
  rw [hsolution]
  -- Expand the objective and combine the disk and linear bounds.
  change (p.1 + 1) ^ (2 : ℕ) + (p.2 + 1) ^ (2 : ℕ) ≤ 8
  nlinarith

/-- The shifted-square objective attains its global maximum on the capped disk at `(1, 1)`. -/
theorem solution_isMaxOn :
    IsMaxOn objective feasibleSet
      solution := by
  -- The global bound on the objective over the feasible set is exactly the `IsMaxOn` condition.
  rw [isMaxOn_iff]
  intro p hp
  exact objective_le_solution_of_mem_feasibleSet hp

end ReasLib.Optimization.CappedDisk
