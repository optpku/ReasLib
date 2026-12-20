/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.QuadraticProgram
public import ReasLib.Optimization.ScalarQuadratic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagonal quadratic minimization on a box

The diagonal quadratic program on `[-1, 1]^n` splits into scalar objectives
`h i * (x i)² / 2 + g i * x i`. The module realizes the box as two blocks of
coordinate inequalities in a quadratic program. When every diagonal entry
is positive, clipping each scalar critical point `-g i / h i` to `[-1, 1]`
gives a global minimizer.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

namespace QuadraticProgram.Box

variable {n : ℕ}

/-- The diagonal Hessian whose diagonal entries are the coordinates of `h`. -/
def hessian (h : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal h.ofLp

/-- The inequality matrix for the unit cube has rows `eⱼᵀ` in its first block and
`-eⱼᵀ` in its second block. -/
def constraintMatrix : Matrix (Fin (n + n)) (Fin n) ℝ :=
  fun i ↦ match finSumFinEquiv.symm i with
  | Sum.inl j => Pi.single j (1 : ℝ)
  | Sum.inr j => Pi.single j (-1 : ℝ)

/-- The right-hand side for both blocks of unit-cube inequalities is constantly `-1`. -/
def constraintBound : EuclideanSpace ℝ (Fin (n + n)) :=
  (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm fun _ ↦ (-1 : ℝ)

/-- The unit cube `[-1, 1]^n` consists of points with each coordinate bounded in absolute value
by one. -/
def feasibleSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, |x i| ≤ 1}

/-- A point lies in the unit cube exactly when every coordinate has absolute value at most one. -/
@[simp] theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ feasibleSet ↔ ∀ i : Fin n, |x i| ≤ 1 :=
  Iff.rfl

/-- The quadratic program with diagonal Hessian specified by `h`, linear term `g`, no equality
constraints, and the two inequality blocks of the unit cube. -/
def problem (h g : EuclideanSpace ℝ (Fin n)) : QuadraticProgram n 0 (n + n) where
  G := hessian h
  hG_symm := Matrix.isSymm_diagonal h.ofLp
  g := g
  Aeq := 0
  beq := 0
  Aineq := constraintMatrix
  bineq := constraintBound

/-- The objective of the diagonal program is half the quadratic form of its Hessian plus the
linear form determined by `g`. -/
@[simp] theorem problem_objective_apply (h g x : EuclideanSpace ℝ (Fin n)) :
    (problem h g).objective x =
      (1 / 2 : ℝ) * dotProduct x ((hessian h).mulVec x) + dotProduct g x :=
  QuadraticProgram.objective_eq (problem h g) x

/-- Each row of the unit-cube constraint matrix extracts a coordinate or its negation. -/
private theorem constraintMatrix_mulVec_sumCases
    (x : Fin n → ℝ) (i : Fin (n + n)) :
    (constraintMatrix.mulVec x) i =
      match finSumFinEquiv.symm i with
      | Sum.inl j => x j
      | Sum.inr j => -x j := by
  rcases hi : finSumFinEquiv.symm i with j | j
  · simp only [Matrix.mulVec, constraintMatrix, hi, single_dotProduct, one_mul]
  · simp only [Matrix.mulVec, constraintMatrix, hi, single_dotProduct, neg_mul, one_mul]

/-- The first block of the constraint matrix reads the selected coordinate. -/
private theorem constraintMatrix_mulVec_castAdd (x : Fin n → ℝ) (j : Fin n) :
    (constraintMatrix.mulVec x) (Fin.castAdd n j) = x j := by
  simpa only [finSumFinEquiv_symm_apply_castAdd] using
    constraintMatrix_mulVec_sumCases x (Fin.castAdd n j)

/-- The second block of the constraint matrix reads the negated selected coordinate. -/
private theorem constraintMatrix_mulVec_natAdd (x : Fin n → ℝ) (j : Fin n) :
    (constraintMatrix.mulVec x) (Fin.natAdd n j) = -x j := by
  simpa only [finSumFinEquiv_symm_apply_natAdd] using
    constraintMatrix_mulVec_sumCases x (Fin.natAdd n j)

/-- The two shifts of a finite index agree when the added dimension is its own dimension. -/
private theorem addNat_eq_natAdd (j : Fin n) : j.addNat n = Fin.natAdd n j := by
  ext
  exact Nat.add_comm _ _

/-- The feasible set of the diagonal program is the unit cube. -/
theorem feasibleSet_eq_problem_feasibleSet (h g : EuclideanSpace ℝ (Fin n)) :
    feasibleSet = (problem h g).feasibleSet := by
  ext x
  rw [Box.mem_feasibleSet_iff, QuadraticProgram.mem_feasibleSet_iff]
  constructor
  · intro hx
    constructor
    · -- There are no equality rows.
      funext i
      exact Fin.elim0 i
    · intro i
      change (-1 : ℝ) ≤ (constraintMatrix.mulVec x.ofLp) i
      rw [constraintMatrix_mulVec_sumCases]
      rcases finSumFinEquiv.symm i with j | j
      · exact (abs_le.mp (hx j)).1
      · exact neg_le_neg (abs_le.mp (hx j)).2
  · intro hx j
    have hleft := hx.2 (Fin.castAdd n j)
    change (-1 : ℝ) ≤ (constraintMatrix.mulVec x.ofLp) (Fin.castAdd n j) at hleft
    rw [constraintMatrix_mulVec_castAdd] at hleft
    have hright := hx.2 (j.addNat n)
    change (-1 : ℝ) ≤ (constraintMatrix.mulVec x.ofLp) (j.addNat n) at hright
    rw [addNat_eq_natAdd, constraintMatrix_mulVec_natAdd] at hright
    exact abs_le.mpr ⟨hleft, by simpa only [neg_neg] using neg_le_neg hright⟩

/-- The point obtained by clipping every scalar critical point `-g i / h i` to `[-1, 1]`. -/
def clippedPoint (h g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ max (-1 : ℝ) (min 1 (-g i / h i))

/-- The `i`-th coordinate of the clipped point is `max (-1) (min 1 (-g i / h i))`. -/
@[simp] theorem clippedPoint_apply (h g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    clippedPoint h g i = max (-1 : ℝ) (min 1 (-g i / h i)) :=
  rfl

/-- The diagonal program's objective is the sum of its independent scalar quadratics. -/
theorem objective_eq_sum (h g x : EuclideanSpace ℝ (Fin n)) :
    (problem h g).objective x =
      ∑ i : Fin n, ((1 / 2 : ℝ) * h i * x i ^ 2 + g i * x i) := by
  simp only [problem_objective_apply, hessian, dotProduct, Matrix.mulVec_diagonal]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every coordinate of the clipped point lies in `[-1, 1]` for all coefficients `h` and `g`. -/
theorem clippedPoint_mem_feasibleSet (h g : EuclideanSpace ℝ (Fin n)) :
    clippedPoint h g ∈ feasibleSet := by
  refine (Box.mem_feasibleSet_iff _).2 fun i ↦ abs_le.mpr ?_
  have hIcc : (-1 : ℝ) ≤ 1 := by norm_num
  rw [clippedPoint_apply, ← Set.coe_projIcc _ _ hIcc]
  exact (Set.projIcc (-1) 1 hIcc (-g i / h i)).property

/-- For positive diagonal entries, the coordinatewise clipped critical point minimizes the
diagonal quadratic objective over the unit cube. -/
theorem isMinOn_clippedPoint (h g : EuclideanSpace ℝ (Fin n))
    (h_pos : ∀ i : Fin n, 0 < h i) :
    IsMinOn (problem h g).objective feasibleSet (clippedPoint h g) := by
  rw [isMinOn_iff]
  intro y hy
  rw [objective_eq_sum, objective_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [clippedPoint_apply] using
    ReasLib.scalarQuadratic_le_atClippedPoint (r := 1) (h i) (g i) (y i)
      (h_pos i) ((Box.mem_feasibleSet_iff y).1 hy i)

end QuadraticProgram.Box
