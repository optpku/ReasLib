module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Nearest point on an elliptic section

The feasible set is the intersection of the plane `x₀ + x₁ = 1` with the
ellipsoid `x₀² + 2 x₁² + x₂² = 1`. The squared distance to the origin exceeds its
value at `(1/3, 2/3, 0)` by `(x₀ - 1/3)² + (2/3) x₂²`. This identity proves
that the displayed point is the unique nearest point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapters 8 and 11.
-/

@[expose] public section

noncomputable section

namespace EllipticSection

/-- The elliptic section consists of the points `x` satisfying
`x 0 + x 1 = 1` and `x 0^2 + 2 * x 1^2 + x 2^2 = 1`. -/
def feasibleSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 + x 1 = 1 ∧ (x 0) ^ (2 : ℕ) + 2 * (x 1) ^ (2 : ℕ) + (x 2) ^ (2 : ℕ) = 1}

/-- Membership in `feasibleSet` is exactly the affine and quadratic equations defining
the elliptic section. -/
theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ feasibleSet ↔
      x 0 + x 1 = 1 ∧
        (x 0) ^ (2 : ℕ) + 2 * (x 1) ^ (2 : ℕ) + (x 2) ^ (2 : ℕ) = 1 :=
  Iff.rfl

/-- The squared distance from `x` to the origin. -/
def squaredNorm (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x 0) ^ (2 : ℕ) + (x 1) ^ (2 : ℕ) + (x 2) ^ (2 : ℕ)

/-- The sum of the three squared coordinates equals the squared Euclidean norm. -/
theorem squaredNorm_eq_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    squaredNorm x = ‖x‖ ^ (2 : ℕ) := by
  simpa only [squaredNorm, Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq x).symm

/-- The candidate nearest point to the origin is `(1 / 3, 2 / 3, 0)`. -/
def nearestPoint : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 ((1 : ℝ) / 3) + EuclideanSpace.single 1 ((2 : ℝ) / 3)

/-- The candidate’s first coordinate is `1 / 3`. -/
@[simp] theorem nearestPoint_apply_zero :
    nearestPoint 0 = (1 : ℝ) / 3 := by
  simp [nearestPoint]

/-- The candidate’s second coordinate is `2 / 3`. -/
@[simp] theorem nearestPoint_apply_one :
    nearestPoint 1 = (2 : ℝ) / 3 := by
  simp [nearestPoint]

/-- The candidate’s third coordinate is zero. -/
@[simp] theorem nearestPoint_apply_two :
    nearestPoint 2 = 0 := by
  simp [nearestPoint]

/-- The point `nearestPoint` satisfies both equations defining the elliptic section. -/
theorem nearestPoint_mem_feasibleSet :
    nearestPoint ∈ feasibleSet := by
  -- Check the two defining equations at the explicit KKT candidate `(1 / 3, 2 / 3, 0)`.
  rw [mem_feasibleSet_iff]
  constructor
  · norm_num [nearestPoint_apply_zero, nearestPoint_apply_one]
  · norm_num [nearestPoint_apply_zero, nearestPoint_apply_one,
      nearestPoint_apply_two, pow_two]

/-- Every feasible point satisfies the recentered quadratic constraint around the first coordinate
`1 / 3`. -/
private lemma shifted_constraint_identity
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ feasibleSet) :
    3 * (x 0 - (1 : ℝ) / 3) ^ (2 : ℕ) + (x 2) ^ (2 : ℕ) = 2 * (x 0 - (1 : ℝ) / 3) := by
  rcases (mem_feasibleSet_iff x).mp hx with ⟨hxy, hquad⟩
  have hy : x 1 = 1 - x 0 := by
    linarith
  have hquad' : (x 0) ^ (2 : ℕ) + 2 * (1 - x 0) ^ (2 : ℕ) + (x 2) ^ (2 : ℕ) = 1 := by
    -- Replace `x 1` using the affine constraint so the quadratic equation only involves `x 0`
    -- and `x 2`.
    simpa [hy] using hquad
  -- Recenter the remaining quadratic identity at `x 0 = 1 / 3`.
  nlinarith [hquad']

/-- On the elliptic section, the squared distance to the origin equals the value at `nearestPoint`
plus a nonnegative quadratic gap in the first and third coordinates. -/
lemma squaredNorm_eq_nearestPoint_add
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ feasibleSet) :
    squaredNorm x =
      squaredNorm nearestPoint +
        (x 0 - (1 : ℝ) / 3) ^ (2 : ℕ) + ((2 : ℝ) / 3) * (x 2) ^ (2 : ℕ) := by
  rcases (mem_feasibleSet_iff x).mp hx with ⟨hxy, _hquad⟩
  have hy : x 1 = 1 - x 0 := by
    linarith
  have hshift := shifted_constraint_identity x hx
  have hnearest :
      squaredNorm nearestPoint = (5 : ℝ) / 9 := by
    -- Evaluate the objective at the explicit candidate once, then reuse that scalar value.
    norm_num [squaredNorm, nearestPoint_apply_zero,
      nearestPoint_apply_one, nearestPoint_apply_two, pow_two]
  calc
    squaredNorm x
        = (x 0) ^ (2 : ℕ) + (1 - x 0) ^ (2 : ℕ) + (x 2) ^ (2 : ℕ) := by
            -- Eliminate `x 1` using the affine constraint before comparing to the candidate.
            simp [squaredNorm, hy]
    _ = (5 : ℝ) / 9 + (x 0 - (1 : ℝ) / 3) ^ (2 : ℕ) + ((2 : ℝ) / 3) * (x 2) ^ (2 : ℕ) := by
          -- The shifted feasible-set identity turns the objective into the candidate value plus a
          -- quadratic correction.
          linear_combination ((1 : ℝ) / 3) * hshift
    _ = squaredNorm nearestPoint +
          (x 0 - (1 : ℝ) / 3) ^ (2 : ℕ) + ((2 : ℝ) / 3) * (x 2) ^ (2 : ℕ) := by
          rw [← hnearest]

/-- The point `nearestPoint = (1 / 3, 2 / 3, 0)` minimizes the
squared distance to the origin on the ellipse defined by `x 0 + x 1 = 1` and
`x 0^2 + 2 * x 1^2 + x 2^2 = 1`. -/
theorem isMinOn_squaredNorm :
    IsMinOn squaredNorm feasibleSet nearestPoint := by
  refine isMinOn_iff.mpr ?_
  intro x hx
  have hgap := squaredNorm_eq_nearestPoint_add x hx
  -- Rewrite the target value as the candidate value plus a manifestly nonnegative correction.
  rw [hgap]
  have hsq0 : 0 ≤ (x 0 - (1 : ℝ) / 3) ^ (2 : ℕ) := by
    exact sq_nonneg (x 0 - (1 : ℝ) / 3)
  have hsq2 : 0 ≤ (x 2) ^ (2 : ℕ) := by
    exact sq_nonneg (x 2)
  have hscaled : 0 ≤ ((2 : ℝ) / 3) * (x 2) ^ (2 : ℕ) := by
    exact mul_nonneg (by norm_num) hsq2
  -- Nonnegativity of the two correction terms gives the minimizer inequality immediately.
  linarith

/-- Every feasible minimizer of the squared distance to the origin on the elliptic section
equals `nearestPoint = (1 / 3, 2 / 3, 0)`. The separate membership hypothesis ensures the
minimizer lies on the section, since `IsMinOn` only compares objective values. -/
theorem eq_nearestPoint_of_mem_of_isMinOn
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ feasibleSet)
    (hmin : IsMinOn squaredNorm feasibleSet p) :
    p = nearestPoint := by
  rcases (mem_feasibleSet_iff p).1 hp with ⟨hxy, _⟩
  have hp_le :
      squaredNorm p ≤
        squaredNorm nearestPoint :=
    (isMinOn_iff.mp hmin) nearestPoint nearestPoint_mem_feasibleSet
  have hnearest_le :
      squaredNorm nearestPoint ≤
        squaredNorm p :=
    (isMinOn_iff.mp isMinOn_squaredNorm) p hp
  have hobj :
      squaredNorm p =
        squaredNorm nearestPoint :=
    le_antisymm hp_le hnearest_le
  have hgap := squaredNorm_eq_nearestPoint_add p hp
  rw [hobj] at hgap
  have hx_sq : (p 0 - (1 : ℝ) / 3) ^ (2 : ℕ) = 0 := by
    linarith [sq_nonneg (p 0 - (1 : ℝ) / 3), sq_nonneg (p 2)]
  have hz_sq : (p 2) ^ (2 : ℕ) = 0 := by
    linarith [sq_nonneg (p 0 - (1 : ℝ) / 3), sq_nonneg (p 2)]
  have hx : p 0 = (1 : ℝ) / 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp hx_sq)
  have hy : p 1 = (2 : ℝ) / 3 := by
    linarith
  have hz : p 2 = 0 := sq_eq_zero_iff.mp hz_sq
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa using hx
  · simpa using hy
  · simpa using hz

end EllipticSection
