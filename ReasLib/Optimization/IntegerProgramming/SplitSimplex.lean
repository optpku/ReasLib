/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.IntegerProgramming.SplitRank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split closures of a mixed-integer simplex

For the simplex defined by `0 ≤ y ≤ x₁`, `y ≤ x₂`, and `x₁ + x₂ + 2y ≤ 2`,
the coordinates `x₁` and `x₂` are designated integer. The inequalities
`x₁ ≥ 3y` and `x₂ ≥ 3y` describe the first split closure together with the
original constraints. Every finite iterate contains a point of positive height,
while the mixed-integer hull lies in `y = 0`. Thus `y ≤ 0` has no finite split rank.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapters 5 and 6.
-/

open scoped BigOperators Matrix

public section

namespace ReasLib.Optimization.IntegerProgramming.SplitSimplex

/-- The matrix `A` for the description `P = {v ∈ ℝ^3 | A v ≤ b}` of the simplex. -/
@[expose] def constraintMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  ![![-1, 0, 1], ![0, -1, 1], ![1, 1, 2], ![0, 0, -1]]

/-- The right-hand side vector `b` for the matrix description `P = {v | A v ≤ b}`. -/
@[expose] def rhs : Fin 4 → ℝ :=
  ![0, 0, 2, 0]

/-- The integer-variable index set `I = {x₁, x₂}`. -/
@[expose] def integerIndices : Finset (Fin 3) :=
  {0, 1}

/-- The polyhedron `P` in the coordinate order `(x₁, x₂, y)`. -/
@[expose] def polyhedron : Set (Fin 3 → ℝ) :=
  primal_feasible_region constraintMatrix rhs

/-- Membership in `polyhedron` is exactly the displayed system
`x₁ ≥ y`, `x₂ ≥ y`, `x₁ + x₂ + 2 y ≤ 2`, and `y ≥ 0`. -/
theorem mem_polyhedron_iff
    {v : Fin 3 → ℝ} :
    v ∈ polyhedron ↔
      v 2 ≤ v 0 ∧
        v 2 ≤ v 1 ∧
          v 0 + v 1 + 2 * v 2 ≤ 2 ∧
            0 ≤ v 2 := by
  rw [polyhedron, mem_primal_feasible_region_iff]
  constructor
  · intro hv
    -- Evaluate the four matrix rows at the point.
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    have h3 := hv 3
    norm_num [constraintMatrix, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hyx1, hyx2, hsum, hy⟩ i
    fin_cases i <;>
      norm_num [constraintMatrix, rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> linarith

/-- The mixed-integer set `S = P ∩ (ℤ^2 × ℝ)`. -/
@[expose] def mixedIntegerSet : Set (Fin 3 → ℝ) :=
  mixed_integer_feasible_set constraintMatrix rhs integerIndices

/-- Membership in `mixedIntegerSet` means belonging to `P` with `x₁` and `x₂`
integral. -/
theorem mem_mixedIntegerSet_iff
    {v : Fin 3 → ℝ} :
    v ∈ mixedIntegerSet ↔
      v ∈ polyhedron ∧
        (∃ z : ℤ, v 0 = (z : ℝ)) ∧
          ∃ z : ℤ, v 1 = (z : ℝ) := by
  rw [mixedIntegerSet, mem_mixed_integer_feasible_set_iff, polyhedron,
    mem_primal_feasible_region_iff]
  constructor
  · rintro ⟨hv, hint⟩
    -- Specialize the integrality condition to the two integer coordinates.
    exact ⟨hv, hint 0 (by simp [integerIndices]), hint 1 (by simp [integerIndices])⟩
  · rintro ⟨hv, hz0, hz1⟩
    refine ⟨hv, ?_⟩
    intro j hj
    fin_cases j
    · exact hz0
    · exact hz1
    · simp [integerIndices] at hj

/-- The coefficient vector encoding the inequality `x₁ ≥ 3 y` as `α x ≤ 0`. -/
@[expose] def x1CutCoeffs : Fin 3 → ℝ :=
  ![-1, 0, 3]

/-- The coefficient vector encoding the inequality `x₂ ≥ 3 y` as `α x ≤ 0`. -/
@[expose] def x2CutCoeffs : Fin 3 → ℝ :=
  ![0, -1, 3]

/-- The split `x₁ ≤ 0 ∨ x₁ ≥ 1` over the integer variables `{x₁, x₂}` used to derive
`x₁ ≥ 3 y`. -/
@[expose] def x1Split : Split integerIndices where
  π := ![(1 : ℤ), 0, 0]
  π0 := 0
  nonzero := by
    intro hπ
    have h0 := congrFun hπ 0
    norm_num at h0
  zero_on_continuous := by
    intro j hj
    fin_cases j <;> simp [integerIndices] at hj ⊢

/-- The split `x₂ ≤ 0 ∨ x₂ ≥ 1` over the integer variables `{x₁, x₂}` used to derive
`x₂ ≥ 3 y`. -/
@[expose] def x2Split : Split integerIndices where
  π := ![0, (1 : ℤ), 0]
  π0 := 0
  nonzero := by
    intro hπ
    have h1 := congrFun hπ 1
    norm_num at h1
  zero_on_continuous := by
    intro j hj
    fin_cases j <;> simp [integerIndices] at hj ⊢

/-- Both branches of the simplex under the `x₁`-coordinate split satisfy the inequality
`x₁ ≥ 3 y`. -/
lemma x1Cut_validOnBranches :
    is_valid_inequality
      (split_branch_lower
          polyhedron
          x1Split.π
          x1Split.π0
        ∪
        split_branch_upper
          polyhedron
          x1Split.π
          x1Split.π0)
      x1CutCoeffs
      0 := by
  rw [is_valid_inequality_iff]
  intro v hv
  rcases hv with hv | hv
  · -- On the lower branch, `x₁ ≤ 0` together with `0 ≤ y ≤ x₁` forces `y = 0`.
    rcases (mem_split_branch_lower_iff).1 hv with ⟨hvP, hvSplit⟩
    rcases (mem_polyhedron_iff).1 hvP with ⟨hyx1, hyx2, hsum, hy⟩
    have hx1le : v 0 ≤ 0 := by
      simpa [x1Split, Int.realDotProduct_eq_sum, Fin.sum_univ_three, Matrix.cons_val_two] using hvSplit
    have hyEq : v 2 = 0 := by
      linarith
    have hthree : 3 * v 2 ≤ v 0 := by
      linarith [hyx1, hyEq]
    have hdot : -v 0 + 3 * v 2 ≤ 0 := by
      linarith
    simpa [x1CutCoeffs, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] using hdot
  · -- On the upper branch, `x₁ ≥ 1` and the polyhedron inequalities imply `3y ≤ 1 ≤ x₁`.
    rcases (mem_split_branch_upper_iff).1 hv with ⟨hvP, hvSplit⟩
    rcases (mem_polyhedron_iff).1 hvP with ⟨hyx1, hyx2, hsum, hy⟩
    have hx1ge : 1 ≤ v 0 := by
      simpa [x1Split, Int.realDotProduct_eq_sum, Fin.sum_univ_three, Matrix.cons_val_two] using hvSplit
    have hthreeToOne : 3 * v 2 ≤ 1 := by
      linarith
    have hthree : 3 * v 2 ≤ v 0 := by
      linarith
    have hdot : -v 0 + 3 * v 2 ≤ 0 := by
      linarith
    simpa [x1CutCoeffs, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] using hdot

/-- Both branches of the simplex under the `x₂`-coordinate split satisfy the inequality
`x₂ ≥ 3 y`. -/
lemma x2Cut_validOnBranches :
    is_valid_inequality
      (split_branch_lower
          polyhedron
          x2Split.π
          x2Split.π0
        ∪
        split_branch_upper
          polyhedron
          x2Split.π
          x2Split.π0)
      x2CutCoeffs
      0 := by
  rw [is_valid_inequality_iff]
  intro v hv
  rcases hv with hv | hv
  · -- On the lower branch, `x₂ ≤ 0` together with `0 ≤ y ≤ x₂` again forces `y = 0`.
    rcases (mem_split_branch_lower_iff).1 hv with ⟨hvP, hvSplit⟩
    rcases (mem_polyhedron_iff).1 hvP with ⟨hyx1, hyx2, hsum, hy⟩
    have hx2le : v 1 ≤ 0 := by
      simpa [x2Split, Int.realDotProduct_eq_sum, Fin.sum_univ_three, Matrix.cons_val_two] using hvSplit
    have hyEq : v 2 = 0 := by
      linarith
    have hthree : 3 * v 2 ≤ v 1 := by
      linarith [hyx2, hyEq]
    have hdot : -v 1 + 3 * v 2 ≤ 0 := by
      linarith
    simpa [x2CutCoeffs, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] using hdot
  · -- On the upper branch, `x₂ ≥ 1` and the polyhedron inequalities imply `3y ≤ 1 ≤ x₂`.
    rcases (mem_split_branch_upper_iff).1 hv with ⟨hvP, hvSplit⟩
    rcases (mem_polyhedron_iff).1 hvP with ⟨hyx1, hyx2, hsum, hy⟩
    have hx2ge : 1 ≤ v 1 := by
      simpa [x2Split, Int.realDotProduct_eq_sum, Fin.sum_univ_three, Matrix.cons_val_two] using hvSplit
    have hthreeToOne : 3 * v 2 ≤ 1 := by
      linarith
    have hthree : 3 * v 2 ≤ v 1 := by
      linarith
    have hdot : -v 1 + 3 * v 2 ≤ 0 := by
      linarith
    simpa [x2CutCoeffs, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] using hdot

/-- The inequality `x₁ ≥ 3 y` is valid on the split polyhedron of `x1Split`. -/
theorem x1Cut_validOnSplitPolyhedron
    {v : Fin 3 → ℝ}
    (hv : v ∈ split_polyhedron constraintMatrix rhs x1Split) :
    x1CutCoeffs ⬝ᵥ v ≤ 0 := by
  -- Validity on the two split branches extends unchanged to their convex hull.
  have hvalid :
      is_valid_inequality
        (split_polyhedron constraintMatrix rhs x1Split)
        x1CutCoeffs
        0 := by
    exact (is_valid_inequality_convexHull_iff
        (S :=
          split_branch_lower
              polyhedron
              x1Split.π
              x1Split.π0
            ∪
            split_branch_upper
              polyhedron
              x1Split.π
              x1Split.π0)
        (α := x1CutCoeffs)
        (β := 0)).2 x1Cut_validOnBranches
  exact is_valid_inequality_iff.mp hvalid hv

/-- The inequality `x₂ ≥ 3 y` is valid on the split polyhedron of `x2Split`. -/
theorem x2Cut_validOnSplitPolyhedron
    {v : Fin 3 → ℝ}
    (hv : v ∈ split_polyhedron constraintMatrix rhs x2Split) :
    x2CutCoeffs ⬝ᵥ v ≤ 0 := by
  -- The symmetric `x₂` branch argument also transfers from the union to the split hull.
  have hvalid :
      is_valid_inequality
        (split_polyhedron constraintMatrix rhs x2Split)
        x2CutCoeffs
        0 := by
    exact (is_valid_inequality_convexHull_iff
        (S :=
          split_branch_lower
              polyhedron
              x2Split.π
              x2Split.π0
            ∪
            split_branch_upper
              polyhedron
              x2Split.π
              x2Split.π0)
        (α := x2CutCoeffs)
        (β := 0)).2 x2Cut_validOnBranches
  exact is_valid_inequality_iff.mp hvalid hv

/-- The inequality `x₁ ≥ 3 y` is a split inequality for the mixed-integer set
associated to `constraintMatrix`, `rhs`, and `integerIndices`. -/
theorem x1Cut_isSplitInequality :
    IsSplitInequality constraintMatrix rhs
      integerIndices x1CutCoeffs 0 := by
  rw [isSplitInequality_iff_valid_on_split_polyhedron]
  -- Package the explicit `x₁` split witness with the split-polyhedron validity theorem.
  refine ⟨x1Split, ?_⟩
  rw [is_valid_inequality_iff]
  intro v hv
  exact x1Cut_validOnSplitPolyhedron hv

/-- The inequality `x₂ ≥ 3 y` is a split inequality for the mixed-integer set
associated to `constraintMatrix`, `rhs`, and `integerIndices`. -/
theorem x2Cut_isSplitInequality :
    IsSplitInequality constraintMatrix rhs
      integerIndices x2CutCoeffs 0 := by
  rw [isSplitInequality_iff_valid_on_split_polyhedron]
  -- Package the explicit `x₂` split witness with the symmetric validity theorem.
  refine ⟨x2Split, ?_⟩
  rw [is_valid_inequality_iff]
  intro v hv
  exact x2Cut_validOnSplitPolyhedron hv

/-- Both coordinate inequalities `x₁ ≥ 3 y` and `x₂ ≥ 3 y`
are split inequalities for the mixed-integer set associated to `constraintMatrix`,
`rhs`, and `integerIndices`. -/
theorem splitInequalities :
    IsSplitInequality constraintMatrix rhs
      integerIndices x1CutCoeffs 0 ∧
      IsSplitInequality constraintMatrix rhs
        integerIndices x2CutCoeffs 0 := by
  -- The two coordinate-specific split certificates established above are exactly the claim.
  constructor
  · exact x1Cut_isSplitInequality
  · exact x2Cut_isSplitInequality

noncomputable section

/-- The tetrahedron cut out by `x₁ ≥ 3y`, `x₂ ≥ 3y`, `x₁ + x₂ + 2y ≤ 2`, and `y ≥ 0`. -/
@[expose] def closurePolyhedron : Set (Fin 3 → ℝ) :=
  {v : Fin 3 → ℝ |
    v 0 ≥ 3 * v 2 ∧
      v 1 ≥ 3 * v 2 ∧
        v 0 + v 1 + 2 * v 2 ≤ 2 ∧
          v 2 ≥ 0}

/-- The origin vertex of the split closure. -/
private def origin : Fin 3 → ℝ :=
  ![0, 0, 0]

/-- The `x₁`-axis base vertex `(2, 0, 0)`. -/
private def x1AxisVertex : Fin 3 → ℝ :=
  ![2, 0, 0]

/-- The `x₂`-axis base vertex `(0, 2, 0)`. -/
private def x2AxisVertex : Fin 3 → ℝ :=
  ![0, 2, 0]

/-- The apex `(3/4, 3/4, 1/4)` of the split closure. -/
private def closureApex : Fin 3 → ℝ :=
  ![(3 / 4 : ℝ), (3 / 4 : ℝ), (1 / 4 : ℝ)]

/-- The original apex `(1/2, 1/2, 1/2)` of `P`. -/
private def polyhedronApex : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- The base point `(1, 1, 0)` used in the vertical midpoint
decomposition of the split-closure apex. -/
private def baseMidpoint : Fin 3 → ℝ :=
  ![(1 : ℝ), (1 : ℝ), 0]

/-- The point `(1, 1/3, 1/3)` used when the supported split
coefficients sum to `1`. -/
private def leftUpperPoint : Fin 3 → ℝ :=
  ![(1 : ℝ), (1 / 3 : ℝ), (1 / 3 : ℝ)]

/-- The point `(1/3, 1, 1/3)` used by the symmetric
sum-`1` decomposition. -/
private def rightUpperPoint : Fin 3 → ℝ :=
  ![(1 / 3 : ℝ), (1 : ℝ), (1 / 3 : ℝ)]

/-- The ordered vertices of `closurePolyhedron`: the origin, the two axis vertices,
and the apex `(3/4, 3/4, 1/4)`. -/
@[expose] def closureVertices : Fin 4 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![2, 0, 0]
  | 2 => ![0, 2, 0]
  | 3 => ![3 / 4, 3 / 4, 1 / 4]

/-- The split-closure tetrahedron is convex. -/
private lemma closurePolyhedron_convex :
    Convex ℝ closurePolyhedron := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx2, hx3⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The strengthened `x₁ ≥ 3 y` inequality is convex.
    have hax : a * (3 * x 2) ≤ a * x 0 := by
      gcongr
    have hby : b * (3 * y 2) ≤ b * y 0 := by
      gcongr
    have hineq : 3 * (a * x 2 + b * y 2) ≤ a * x 0 + b * y 0 := by
      linarith
    simpa [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, add_comm, add_left_comm, add_assoc]
      using hineq
  · -- The symmetric inequality `x₂ ≥ 3 y` is handled identically.
    have hax : a * (3 * x 2) ≤ a * x 1 := by
      gcongr
    have hby : b * (3 * y 2) ≤ b * y 1 := by
      gcongr
    have hineq : 3 * (a * x 2 + b * y 2) ≤ a * x 1 + b * y 1 := by
      linarith
    simpa [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, add_comm, add_left_comm, add_assoc]
      using hineq
  · -- The remaining defining inequalities are the same ones from the original tetrahedron.
    have hax : a * (x 0 + x 1 + 2 * x 2) ≤ a * 2 := by
      gcongr
    have hby : b * (y 0 + y 1 + 2 * y 2) ≤ b * 2 := by
      gcongr
    have hineq :
        a * (x 0 + x 1 + 2 * x 2) + b * (y 0 + y 1 + 2 * y 2) ≤ 2 := by
      nlinarith
    simpa [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, add_assoc, add_left_comm, add_comm,
      two_mul, left_distrib, right_distrib] using hineq
  · -- The nonnegativity constraint is convex for the same reason as above.
    have hax : 0 ≤ a * x 2 := mul_nonneg ha hx3
    have hby : 0 ≤ b * y 2 := mul_nonneg hb hy3
    have hineq : 0 ≤ a * x 2 + b * y 2 := by
      linarith
    simpa [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, add_assoc, add_left_comm, add_comm]
      using hineq

/-- The halfspace `x₁ ≥ 3y` is convex. -/
private lemma x1CutHalfspace_convex :
    Convex ℝ {v : Fin 3 → ℝ | v 0 ≥ 3 * v 2} := by
  intro x hx y hy a b ha hb hab
  -- This halfspace is stable under convex combinations by linearity.
  have hx' : 3 * x 2 ≤ x 0 := by
    simpa using hx
  have hy' : 3 * y 2 ≤ y 0 := by
    simpa using hy
  have hax : a * (3 * x 2) ≤ a * x 0 := by
    gcongr
  have hby : b * (3 * y 2) ≤ b * y 0 := by
    gcongr
  have hineq : 3 * (a * x 2 + b * y 2) ≤ a * x 0 + b * y 0 := by
    linarith
  simpa [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, add_comm, add_left_comm, add_assoc]
    using hineq

/-- The symmetric halfspace `x₂ ≥ 3y` is convex. -/
private lemma x2CutHalfspace_convex :
    Convex ℝ {v : Fin 3 → ℝ | v 1 ≥ 3 * v 2} := by
  intro x hx y hy a b ha hb hab
  -- The symmetric halfspace is handled in the same way.
  have hx' : 3 * x 2 ≤ x 1 := by
    simpa using hx
  have hy' : 3 * y 2 ≤ y 1 := by
    simpa using hy
  have hax : a * (3 * x 2) ≤ a * x 1 := by
    gcongr
  have hby : b * (3 * y 2) ≤ b * y 1 := by
    gcongr
  have hineq : 3 * (a * x 2 + b * y 2) ≤ a * x 1 + b * y 1 := by
    linarith
  simpa [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, add_comm, add_left_comm, add_assoc]
    using hineq

/-- A supported split vector has zero `y`-coefficient because the
continuous index is `2`. -/
private lemma supportedThird_zero
    {π : Fin 3 → ℤ}
    (hπsupport : ∀ j : Fin 3, j ∉ (↑integerIndices : Set (Fin 3)) → π j = 0) :
    π 2 = 0 := by
  have h2 : (2 : Fin 3) ∉ (↑integerIndices : Set (Fin 3)) := by
    simp [integerIndices]
  exact hπsupport 2 h2

/-- On supported split vectors, `Int.realDotProduct` depends only on the
integral coordinates `x₁` and `x₂`. -/
private lemma splitDot_eq_twoTerms
    {π : Fin 3 → ℤ}
    {v : Fin 3 → ℝ}
    (hπsupport : ∀ j : Fin 3, j ∉ (↑integerIndices : Set (Fin 3)) → π j = 0) :
    Int.realDotProduct π v = (π 0 : ℝ) * v 0 + (π 1 : ℝ) * v 1 := by
  have h2 : π 2 = 0 := supportedThird_zero hπsupport
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_three]
  simp [h2]

/-- The origin belongs to `P`. -/
private lemma origin_mem_polyhedron :
    origin ∈ polyhedron := by
  rw [mem_polyhedron_iff]
  norm_num [origin, Matrix.cons_val_two]

/-- `(2, 0, 0)` belongs to `P`. -/
private lemma x1AxisVertex_mem_polyhedron :
    x1AxisVertex ∈ polyhedron := by
  rw [mem_polyhedron_iff]
  norm_num [x1AxisVertex, Matrix.cons_val_two]

/-- `(0, 2, 0)` belongs to `P`. -/
private lemma x2AxisVertex_mem_polyhedron :
    x2AxisVertex ∈ polyhedron := by
  rw [mem_polyhedron_iff]
  norm_num [x2AxisVertex, Matrix.cons_val_two]

/-- `(3/4, 3/4, 1/4)` belongs to the split-closure polyhedron. -/
private lemma closureApex_mem_closurePolyhedron :
    closureApex ∈ closurePolyhedron := by
  -- The apex is obtained by a direct coordinate check in the tetrahedron.
  simp [closureApex, closurePolyhedron]
  norm_num

/-- `(1/2, 1/2, 1/2)` belongs to `P`. -/
private lemma polyhedronApex_mem_polyhedron :
    polyhedronApex ∈ polyhedron := by
  rw [mem_polyhedron_iff]
  norm_num [polyhedronApex, Matrix.cons_val_two]

/-- `(1, 1, 0)` belongs to `P`. -/
private lemma baseMidpoint_mem_polyhedron :
    baseMidpoint ∈ polyhedron := by
  rw [mem_polyhedron_iff]
  norm_num [baseMidpoint, Matrix.cons_val_two]

/-- `(1, 1/3, 1/3)` belongs to `P`. -/
private lemma leftUpperPoint_mem_polyhedron :
    leftUpperPoint ∈ polyhedron := by
  rw [mem_polyhedron_iff]
  norm_num [leftUpperPoint, Matrix.cons_val_two]

/-- `(1/3, 1, 1/3)` belongs to `P`. -/
private lemma rightUpperPoint_mem_polyhedron :
    rightUpperPoint ∈ polyhedron := by
  rw [mem_polyhedron_iff]
  norm_num [rightUpperPoint, Matrix.cons_val_two]

/-- The split value of the origin is `0`. -/
private lemma splitDot_origin
    (π : Fin 3 → ℤ) :
    Int.realDotProduct π origin = 0 := by
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_three]
  simp [origin]

/-- The split value of `(2, 0, 0)` is `2 π₁`. -/
private lemma splitDot_x1AxisVertex
    (π : Fin 3 → ℤ) :
    Int.realDotProduct π x1AxisVertex = (2 * π 0 : ℤ) := by
  -- Only the first coordinate contributes on `(2,0,0)`.
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_three]
  simp [x1AxisVertex]
  ring

/-- The split value of `(0, 2, 0)` is `2 π₂`. -/
private lemma splitDot_x2AxisVertex
    (π : Fin 3 → ℤ) :
    Int.realDotProduct π x2AxisVertex = (2 * π 1 : ℤ) := by
  -- Only the second coordinate contributes on `(0,2,0)`.
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_three]
  simp [x2AxisVertex]
  ring

/-- The split value of `(1, 1, 0)` is `π₁ + π₂`. -/
private lemma splitDot_baseMidpoint
    (π : Fin 3 → ℤ) :
    Int.realDotProduct π baseMidpoint = ((π 0 + π 1 : ℤ) : ℝ) := by
  -- The base midpoint has zero `y`-coordinate.
  rw [Int.realDotProduct_eq_sum, Fin.sum_univ_three]
  simp [baseMidpoint]

/-- The original apex evaluates to half of the supported coefficient
sum. -/
private lemma splitDot_polyhedronApex
    (π : Fin 3 → ℤ)
    (hπsupport : ∀ j : Fin 3, j ∉ (↑integerIndices : Set (Fin 3)) → π j = 0) :
    Int.realDotProduct π polyhedronApex =
      ((π 0 + π 1 : ℤ) : ℝ) / 2 := by
  have hdot := splitDot_eq_twoTerms (v := polyhedronApex) hπsupport
  rw [hdot]
  norm_num [polyhedronApex]
  ring

/-- The split-closure apex evaluates to three quarters of the supported
coefficient sum. -/
private lemma splitDot_closureApex
    (π : Fin 3 → ℤ)
    (hπsupport : ∀ j : Fin 3, j ∉ (↑integerIndices : Set (Fin 3)) → π j = 0) :
    Int.realDotProduct π closureApex =
      3 * ((π 0 + π 1 : ℤ) : ℝ) / 4 := by
  have hdot := splitDot_eq_twoTerms (v := closureApex) hπsupport
  rw [hdot]
  norm_num [closureApex]
  ring

/-- `(1, 1/3, 1/3)` evaluates to `π₁ + π₂/3` under supported split
vectors. -/
private lemma splitDot_leftUpperPoint
    (π : Fin 3 → ℤ)
    (hπsupport : ∀ j : Fin 3, j ∉ (↑integerIndices : Set (Fin 3)) → π j = 0) :
    Int.realDotProduct π leftUpperPoint =
      (π 0 : ℝ) + (π 1 : ℝ) / 3 := by
  have hdot := splitDot_eq_twoTerms (v := leftUpperPoint) hπsupport
  rw [hdot]
  norm_num [leftUpperPoint]
  ring

/-- `(1/3, 1, 1/3)` evaluates to `π₁/3 + π₂` under supported split
vectors. -/
private lemma splitDot_rightUpperPoint
    (π : Fin 3 → ℤ)
    (hπsupport : ∀ j : Fin 3, j ∉ (↑integerIndices : Set (Fin 3)) → π j = 0) :
    Int.realDotProduct π rightUpperPoint =
      (π 0 : ℝ) / 3 + (π 1 : ℝ) := by
  have hdot := splitDot_eq_twoTerms (v := rightUpperPoint) hπsupport
  rw [hdot]
  norm_num [rightUpperPoint]
  ring

/-- The split-closure apex is the midpoint of `(1, 1, 0)` and
the original apex `(1/2, 1/2, 1/2)`. -/
private lemma closureApex_mem_verticalSegment :
    closureApex ∈
      segment ℝ baseMidpoint polyhedronApex := by
  refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  ext i
  fin_cases i <;> norm_num [closureApex, baseMidpoint,
    polyhedronApex]

/-- The apex is also on the segment joining `(0, 2, 0)` and
`(1, 1/3, 1/3)`. -/
private lemma closureApex_mem_leftSegment :
    closureApex ∈
      segment ℝ x2AxisVertex leftUpperPoint := by
  refine ⟨(1 / 4 : ℝ), (3 / 4 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  ext i
  fin_cases i <;> norm_num [closureApex, x2AxisVertex,
    leftUpperPoint]

/-- By symmetry, the apex lies on the segment joining `(2, 0, 0)` and
`(1/3, 1, 1/3)`. -/
private lemma closureApex_mem_rightSegment :
    closureApex ∈
      segment ℝ x1AxisVertex rightUpperPoint := by
  refine ⟨(1 / 4 : ℝ), (3 / 4 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  ext i
  fin_cases i <;> norm_num [closureApex, x1AxisVertex,
    rightUpperPoint]

/-- If a supported split sees positive total coefficient sum on
`x₁ + x₂`, then the apex can be placed between one lower-branch point and one upper-branch point. -/
private lemma closureApex_mem_splitHull_of_pos_sum
    (π : Fin 3 → ℤ)
    (π0 : ℤ)
    (hπsupport : ∀ j : Fin 3, j ∉ (↑integerIndices : Set (Fin 3)) → π j = 0)
    (hs_pos : 0 < π 0 + π 1)
    (hstripLower : (π0 : ℝ) < Int.realDotProduct π closureApex)
    (hstripUpper : Int.realDotProduct π closureApex < (π0 : ℝ) + 1) :
    closureApex ∈ split_hull polyhedron π π0 := by
  let s : ℤ := π 0 + π 1
  have hs_pos' : 0 < s := by
    simpa [s] using hs_pos
  have hapex_dot : Int.realDotProduct π closureApex = 3 * (s : ℝ) / 4 := by
    simpa [s] using splitDot_closureApex π hπsupport
  have hlow_int : 4 * π0 < 3 * s := by
    have hreal : (4 : ℝ) * (π0 : ℝ) < (3 : ℝ) * (s : ℝ) := by
      rw [hapex_dot] at hstripLower
      nlinarith
    exact_mod_cast hreal
  have hupp_int : 3 * s < 4 * π0 + 4 := by
    have hreal : (3 : ℝ) * (s : ℝ) < (4 : ℝ) * (π0 : ℝ) + 4 := by
      rw [hapex_dot] at hstripUpper
      nlinarith
    exact_mod_cast hreal
  by_cases hs_two : 2 ≤ s
  · -- The large-sum case uses the vertical midpoint decomposition between `(1,1,0)` and the
    -- original apex `(1/2,1/2,1/2)`.
    have hs_le_twopi0 : s ≤ 2 * π0 := by
      omega
    have hpi0p1_le_s : π0 + 1 ≤ s := by
      omega
    have hLower :
        polyhedronApex ∈
          split_branch_lower polyhedron π π0 := by
      have hbranch : Int.realDotProduct π polyhedronApex ≤ (π0 : ℝ) := by
        rw [splitDot_polyhedronApex π hπsupport]
        have hreal : (s : ℝ) ≤ 2 * (π0 : ℝ) := by
          exact_mod_cast hs_le_twopi0
        nlinarith
      exact (mem_split_branch_lower_iff).2
        ⟨polyhedronApex_mem_polyhedron, hbranch⟩
    have hUpper :
        baseMidpoint ∈
          split_branch_upper polyhedron π π0 := by
      have hbranch : (π0 : ℝ) + 1 ≤ Int.realDotProduct π baseMidpoint := by
        rw [splitDot_baseMidpoint π]
        exact_mod_cast hpi0p1_le_s
      exact (mem_split_branch_upper_iff).2
        ⟨baseMidpoint_mem_polyhedron, hbranch⟩
    have hUnionLower :
        polyhedronApex ∈
          split_branch_lower polyhedron π π0 ∪
            split_branch_upper polyhedron π π0 := by
      exact Or.inl hLower
    have hUnionUpper :
        baseMidpoint ∈
          split_branch_lower polyhedron π π0 ∪
            split_branch_upper polyhedron π π0 := by
      exact Or.inr hUpper
    exact segment_subset_convexHull hUnionUpper hUnionLower
      closureApex_mem_verticalSegment
  · -- When the supported coefficient sum is `1`, one endpoint decomposition hits an integral
    -- branch point at `0` and the other endpoint hits the opposite branch at `1`.
    have hs_one : s = 1 := by
      omega
    have hpi0_zero : π0 = 0 := by
      omega
    have hcoeff : π 1 ≤ 0 ∨ π 0 ≤ 0 := by
      omega
    rcases hcoeff with hcoeff | hcoeff
    · have hLower :
          x2AxisVertex ∈
            split_branch_lower polyhedron π π0 := by
        have hbranch : Int.realDotProduct π x2AxisVertex ≤ (π0 : ℝ) := by
          rw [splitDot_x2AxisVertex π, hpi0_zero]
          have hint : (2 * π 1 : ℤ) ≤ 0 := by
            omega
          exact_mod_cast hint
        exact (mem_split_branch_lower_iff).2
          ⟨x2AxisVertex_mem_polyhedron, hbranch⟩
      have hUpper :
          leftUpperPoint ∈
            split_branch_upper polyhedron π π0 := by
        have hbranch : (π0 : ℝ) + 1 ≤ Int.realDotProduct π leftUpperPoint := by
          rw [splitDot_leftUpperPoint π hπsupport, hpi0_zero]
          have hs_one_real : (π 0 : ℝ) + (π 1 : ℝ) = 1 := by
            exact_mod_cast hs_one
          have hcoeff_real : (π 1 : ℝ) ≤ 0 := by
            exact_mod_cast hcoeff
          nlinarith
        exact (mem_split_branch_upper_iff).2
          ⟨leftUpperPoint_mem_polyhedron, hbranch⟩
      have hUnionLower :
          x2AxisVertex ∈
            split_branch_lower polyhedron π π0 ∪
              split_branch_upper polyhedron π π0 := by
        exact Or.inl hLower
      have hUnionUpper :
          leftUpperPoint ∈
            split_branch_lower polyhedron π π0 ∪
              split_branch_upper polyhedron π π0 := by
        exact Or.inr hUpper
      exact segment_subset_convexHull hUnionLower hUnionUpper
        closureApex_mem_leftSegment
    · have hLower :
          x1AxisVertex ∈
            split_branch_lower polyhedron π π0 := by
        have hbranch : Int.realDotProduct π x1AxisVertex ≤ (π0 : ℝ) := by
          rw [splitDot_x1AxisVertex π, hpi0_zero]
          have hint : (2 * π 0 : ℤ) ≤ 0 := by
            omega
          exact_mod_cast hint
        exact (mem_split_branch_lower_iff).2
          ⟨x1AxisVertex_mem_polyhedron, hbranch⟩
      have hUpper :
          rightUpperPoint ∈
            split_branch_upper polyhedron π π0 := by
        have hbranch : (π0 : ℝ) + 1 ≤ Int.realDotProduct π rightUpperPoint := by
          rw [splitDot_rightUpperPoint π hπsupport, hpi0_zero]
          have hs_one_real : (π 0 : ℝ) + (π 1 : ℝ) = 1 := by
            exact_mod_cast hs_one
          have hcoeff_real : (π 0 : ℝ) ≤ 0 := by
            exact_mod_cast hcoeff
          nlinarith
        exact (mem_split_branch_upper_iff).2
          ⟨rightUpperPoint_mem_polyhedron, hbranch⟩
      have hUnionLower :
          x1AxisVertex ∈
            split_branch_lower polyhedron π π0 ∪
              split_branch_upper polyhedron π π0 := by
        exact Or.inl hLower
      have hUnionUpper :
          rightUpperPoint ∈
            split_branch_lower polyhedron π π0 ∪
              split_branch_upper polyhedron π π0 := by
        exact Or.inr hUpper
      exact segment_subset_convexHull hUnionLower hUnionUpper
        closureApex_mem_rightSegment

/-- The apex belongs to every supported split hull. The proof first
handles the easy outside-the-strip cases directly, then flips negative splits and finally uses
explicit segment decompositions in the positive strip case. -/
private lemma closureApex_mem_supportedSplitHull
    (π : Fin 3 → ℤ)
    (π0 : ℤ)
    (_hπnz : π ≠ 0)
    (hπsupport : ∀ j : Fin 3, j ∉ (↑integerIndices : Set (Fin 3)) → π j = 0) :
    closureApex ∈ split_hull polyhedron π π0 := by
  have hapexP : closureApex ∈ polyhedron := by
    rcases closureApex_mem_closurePolyhedron with ⟨h0, h1, h2, h3⟩
    exact mem_polyhedron_iff.mpr ⟨by linarith, by linarith, h2, h3⟩
  by_cases hlower : Int.realDotProduct π closureApex ≤ (π0 : ℝ)
  · exact subset_convexHull ℝ _ (Or.inl (mem_split_branch_lower_iff.mpr ⟨hapexP, hlower⟩))
  · by_cases hupper : (π0 : ℝ) + 1 ≤ Int.realDotProduct π closureApex
    · exact subset_convexHull ℝ _ (Or.inr (mem_split_branch_upper_iff.mpr ⟨hapexP, hupper⟩))
    · have hstripLower : (π0 : ℝ) < Int.realDotProduct π closureApex := by
        linarith
      have hstripUpper : Int.realDotProduct π closureApex < (π0 : ℝ) + 1 := by
        linarith
      let s : ℤ := π 0 + π 1
      have hapex_dot : Int.realDotProduct π closureApex = 3 * (s : ℝ) / 4 := by
        simpa [s] using splitDot_closureApex π hπsupport
      have hs_ne_zero : s ≠ 0 := by
        intro hs_zero
        have hzero_dot : Int.realDotProduct π closureApex = 0 := by
          rw [hapex_dot, hs_zero]
          norm_num
        rw [hzero_dot] at hstripLower hstripUpper
        have hπ0neg : π0 < 0 := by
          exact_mod_cast hstripLower
        have hπ0pos : 0 < π0 + 1 := by
          exact_mod_cast hstripUpper
        omega
      by_cases hs_pos : 0 < s
      · exact closureApex_mem_splitHull_of_pos_sum π π0 hπsupport hs_pos
          hstripLower hstripUpper
      · have hs_neg : 0 < -s := by
          have hs_le : s ≤ 0 := le_of_not_gt hs_pos
          omega
        have hnegSupport : ∀ j : Fin 3, j ∉ (↑integerIndices : Set (Fin 3)) → (-π) j = 0 := by
          intro j hj
          have hzero : π j = 0 := hπsupport j hj
          simp [hzero]
        have hnegStripLower : (((-π0 - 1 : ℤ) : ℝ) < Int.realDotProduct (-π) closureApex) := by
          rw [Int.realDotProduct_neg]
          push_cast
          linarith
        have hnegStripUpper :
            Int.realDotProduct (-π) closureApex < (((-π0 - 1 : ℤ) : ℝ) + 1) := by
          rw [Int.realDotProduct_neg]
          push_cast
          linarith
        have hs_neg' : 0 < (-π) 0 + (-π) 1 := by
          dsimp [s] at hs_neg ⊢
          omega
        have hneg :
            closureApex ∈ split_hull polyhedron (-π) (-π0 - 1) :=
          closureApex_mem_splitHull_of_pos_sum (-π) (-π0 - 1)
            hnegSupport hs_neg' hnegStripLower hnegStripUpper
        simpa only [split_hull_neg_eq polyhedron π π0] using hneg

/-- Each vertex of the split-closure tetrahedron already lies in
that tetrahedron. -/
private lemma range_closureVertices_subset_closurePolyhedron :
    Set.range closureVertices ⊆ closurePolyhedron := by
  intro x hx
  rcases hx with ⟨i, rfl⟩
  fin_cases i
  · -- The three base vertices satisfy the target inequalities by inspection.
    simp [closureVertices, closurePolyhedron]
  · simp [closureVertices, closurePolyhedron]
  · simp [closureVertices, closurePolyhedron]
  · exact closureApex_mem_closurePolyhedron

/-- Every point of the split-closure polyhedron is a convex
combination of the four explicit vertices `(0,0,0)`, `(2,0,0)`, `(0,2,0)`, and
`(3/4, 3/4, 1/4)`. -/
private lemma closurePolyhedron_subset_convexHull_vertices :
    closurePolyhedron ⊆
      convexHull ℝ (Set.range closureVertices) := by
  intro v hv
  rcases hv with ⟨hv0, hv1, hv2, hv3⟩
  let w : Fin 4 → ℝ
    | 0 => 1 - v 0 / 2 - v 1 / 2 - v 2
    | 1 => (v 0 - 3 * v 2) / 2
    | 2 => (v 1 - 3 * v 2) / 2
    | 3 => 4 * v 2
  have hw_nonneg : ∀ i : Fin 4, 0 ≤ w i := by
    intro i
    fin_cases i
    · simp [w]
      linarith
    · simp [w]
      linarith
    · simp [w]
      linarith
    · simp [w]
      linarith
  have hw_sum : ∑ i, w i = 1 := by
    simp [w, Fin.sum_univ_four]
    ring
  -- The barycentric coordinates are chosen so that the vertex combination reproduces each
  -- coordinate of `v` exactly.
  refine mem_convexHull_of_exists_fintype w closureVertices hw_nonneg hw_sum
    (fun i ↦ Set.mem_range_self i) ?_
  ext j
  fin_cases j
  all_goals
    simp [w, closureVertices, Fin.sum_univ_four]
    ring_nf

/-- The split-closure polyhedron is exactly the convex hull of
the four explicit vertices. -/
lemma closurePolyhedron_eq_convexHull_vertices :
    closurePolyhedron =
      convexHull ℝ (Set.range closureVertices) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact closurePolyhedron_subset_convexHull_vertices
  · exact convexHull_min
      range_closureVertices_subset_closurePolyhedron
      closurePolyhedron_convex

/-- Let
`P = {(x₁, x₂, y) ∈ ℝ³ | x₁ ≥ y, x₂ ≥ y, x₁ + x₂ + 2 y ≤ 2, y ≥ 0}` and
`S = P ∩ (ℤ² × ℝ)`. Then the mixed split closure of `P` with respect to the integral coordinates
`x₁` and `x₂` is exactly
`{(x₁, x₂, y) ∈ ℝ³ | x₁ ≥ 3 y, x₂ ≥ 3 y, x₁ + x₂ + 2 y ≤ 2, y ≥ 0}`. -/
theorem splitClosure_eq_closurePolyhedron :
    IntegerCoordinateSet.splitClosure (↑integerIndices : Set (Fin 3)) polyhedron =
      closurePolyhedron := by
  have hIndices : (↑integerIndices : Set (Fin 3)).toFinite.toFinset = integerIndices := by
    ext j
    simp
  ext v
  rw [IntegerCoordinateSet.mem_splitClosure_iff]
  constructor
  · rintro ⟨hvP, hvSplits⟩
    let sx1 : Split (↑integerIndices : Set (Fin 3)).toFinite.toFinset := {
      π := x1Split.π
      π0 := x1Split.π0
      nonzero := x1Split.nonzero
      zero_on_continuous := by
        rw [hIndices]
        exact x1Split.zero_on_continuous
    }
    let sx2 : Split (↑integerIndices : Set (Fin 3)).toFinite.toFinset := {
      π := x2Split.π
      π0 := x2Split.π0
      nonzero := x2Split.nonzero
      zero_on_continuous := by
        rw [hIndices]
        exact x2Split.zero_on_continuous
    }
    -- The coordinate splits strengthen the two lower bounds on the integer coordinates.
    have hx1 := x1Cut_validOnSplitPolyhedron (hvSplits sx1)
    have hx2 := x2Cut_validOnSplitPolyhedron (hvSplits sx2)
    simp [x1CutCoeffs, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] at hx1
    simp [x2CutCoeffs, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] at hx2
    have hv0 : 3 * v 2 ≤ v 0 := by linarith
    have hv1 : 3 * v 2 ≤ v 1 := by linarith
    rcases mem_polyhedron_iff.mp hvP with ⟨-, -, hv2, hv3⟩
    exact ⟨hv0, hv1, hv2, hv3⟩
  · intro hv
    refine ⟨?_, ?_⟩
    · -- The split-closure polyhedron strengthens the two `x_i ≥ y` inequalities of `P`.
      rcases hv with ⟨hv0, hv1, hv2, hv3⟩
      exact mem_polyhedron_iff.mpr ⟨by linarith, by linarith, hv2, hv3⟩
    intro s
    rw [closurePolyhedron_eq_convexHull_vertices] at hv
    -- For the reverse inclusion, each explicit vertex lies in every supported split hull, so
    -- convexity of the split hull pulls the whole tetrahedron into that hull.
    have hsubset :
        Set.range closureVertices ⊆
          convexHull ℝ
            (split_branch_lower polyhedron s.π s.π0 ∪
              split_branch_upper polyhedron s.π s.π0) := by
      intro x hx
      rcases hx with ⟨i, rfl⟩
      fin_cases i
      · change origin ∈ split_hull polyhedron s.π s.π0
        exact integral_split_value_mem_split_hull (m := 0)
          origin_mem_polyhedron (by simpa using splitDot_origin s.π)
      · change x1AxisVertex ∈ split_hull polyhedron s.π s.π0
        exact integral_split_value_mem_split_hull (m := 2 * s.π 0)
          x1AxisVertex_mem_polyhedron (splitDot_x1AxisVertex s.π)
      · change x2AxisVertex ∈ split_hull polyhedron s.π s.π0
        exact integral_split_value_mem_split_hull (m := 2 * s.π 1)
          x2AxisVertex_mem_polyhedron (splitDot_x2AxisVertex s.π)
      · change closureApex ∈ split_hull polyhedron s.π s.π0
        apply closureApex_mem_supportedSplitHull s.π s.π0 s.nonzero
        intro j hj
        exact s.coeff_eq_zero_of_not_mem (by simpa [hIndices] using hj)
    -- The explicit convex-hull model of the target tetrahedron now transfers directly into the
    -- split hull generated by the two split branches.
    simpa [split_hull] using (convexHull_min hsubset (convex_convexHull ℝ _)) hv

end

/-- Membership in the simplex is equivalent to nonnegativity of all three coordinates
together with `y ≤ x₁`, `y ≤ x₂`, and `x₁ + x₂ + 2 y ≤ 2`. -/
theorem mem_polyhedron_iff_nonneg
    {v : Fin 3 → ℝ} :
    v ∈ polyhedron ↔
      0 ≤ v 0 ∧
        0 ≤ v 1 ∧
          0 ≤ v 2 ∧
            v 2 ≤ v 0 ∧
              v 2 ≤ v 1 ∧
                v 0 + v 1 + 2 * v 2 ≤ 2 := by
  rw [mem_polyhedron_iff]
  constructor
  · rintro ⟨hyx0, hyx1, hsum, hy⟩
    exact ⟨hy.trans hyx0, hy.trans hyx1, hy, hyx0, hyx1, hsum⟩
  · rintro ⟨_, _, hy, hyx0, hyx1, hsum⟩
    exact ⟨hyx0, hyx1, hsum, hy⟩

/-- The `k`-fold mixed split closure `P^k` of the simplex relative to the integer
coordinates `I = {x₁, x₂}`. -/
@[expose] def iteratedSplitClosure (k : ℕ) : Set (Fin 3 → ℝ) :=
  (IntegerCoordinateSet.splitClosure integerIndices)^[k] polyhedron

/-- The zeroth mixed split closure `P⁰` of the simplex is the original simplex `P`. -/
theorem iteratedSplitClosure_zero :
    iteratedSplitClosure 0 = polyhedron :=
  rfl

/-- The recursive step `P^(k + 1) = (P^k)^split` for the mixed split-closure sequence
of the simplex relative to `I = {x₁, x₂}`. -/
theorem iteratedSplitClosure_succ
    (k : ℕ) :
    iteratedSplitClosure (k + 1) =
      IntegerCoordinateSet.splitClosure integerIndices
        (iteratedSplitClosure k) := by
  simp [iteratedSplitClosure, Function.iterate_succ_apply']

/-- Supported splits on `I = {x₁, x₂}` ignore the continuous
coordinate `y`. -/
private lemma splitDot_eq
    (s : Split ((↑integerIndices : Set (Fin 3)).toFinite.toFinset))
    (v : Fin 3 → ℝ) :
    Int.realDotProduct s.π v = (s.π 0 : ℝ) * v 0 + (s.π 1 : ℝ) * v 1 := by
  -- Rewrite the supported split sum so only the two integer coordinates remain.
  rw [splitDot_eq_sum_filterIntegerIndices]
  simp [integerIndices]

private theorem integral_on_integerIndices
    {v : Fin 3 → ℝ}
    (hz0 : ∃ z : ℤ, v 0 = (z : ℝ))
    (hz1 : ∃ z : ℤ, v 1 = (z : ℝ)) :
    ∀ j ∈ ((↑integerIndices : Set (Fin 3)).toFinite.toFinset), ∃ z : ℤ, v j = (z : ℝ) := by
  intro j hj
  fin_cases j
  · exact hz0
  · exact hz1
  · simp [integerIndices] at hj

/-- Every integral point of the base mixed-integer set survives every
iterated mixed split closure. -/
private theorem mem_iteratedSplitClosure_of_mem_mixedIntegerSet
    {v : Fin 3 → ℝ}
    (hv : v ∈ mixedIntegerSet) :
    ∀ k : ℕ, v ∈ iteratedSplitClosure k := by
  intro k
  induction k with
  | zero =>
      -- At level zero the mixed-integer point is already in the original simplex `P`.
      rcases (mem_mixedIntegerSet_iff.mp hv) with ⟨hvP, _, _⟩
      simpa [iteratedSplitClosure_zero] using hvP
  | succ k ih =>
      -- One more mixed split closure step preserves the point because every split value is integral.
      rcases (mem_mixedIntegerSet_iff.mp hv) with ⟨_, hz0, hz1⟩
      rw [iteratedSplitClosure_succ]
      exact IntegerCoordinateSet.mem_splitClosure_of_integral_coordinates integerIndices ih
        (integral_on_integerIndices hz0 hz1)

/-- Every nonnegative integral base point `(x₁, x₂, 0)` with `x₁ + x₂ ≤ 2`
belongs to the mixed-integer set `S`. -/
private lemma planePoint_mem_mixedIntegerSet
    {x1 x2 : ℤ}
    (hx1 : 0 ≤ x1)
    (hx2 : 0 ≤ x2)
    (hsum : x1 + x2 ≤ 2) :
    ![(x1 : ℝ), (x2 : ℝ), 0] ∈ mixedIntegerSet := by
  rw [mem_mixedIntegerSet_iff]
  refine ⟨?_, ⟨x1, by simp⟩, ⟨x2, by simp⟩⟩
  -- The explicit point lies in the simplex because its third coordinate is zero.
  rw [mem_polyhedron_iff_nonneg]
  have hx1R : 0 ≤ (x1 : ℝ) := by
    exact_mod_cast hx1
  have hx2R : 0 ≤ (x2 : ℝ) := by
    exact_mod_cast hx2
  have hsumR : (x1 : ℝ) + (x2 : ℝ) ≤ 2 := by
    exact_mod_cast hsum
  refine ⟨hx1R, hx2R, by simp, by simpa using hx1R, by simpa using hx2R, ?_⟩
  simpa using hsumR

/-- Every point of the mixed-integer set lies in the plane `y = 0`. -/
private lemma y_eq_zero_of_mem_mixedIntegerSet
    {v : Fin 3 → ℝ}
    (hv : v ∈ mixedIntegerSet) :
    v 2 = 0 := by
  rcases (mem_mixedIntegerSet_iff.mp hv) with ⟨hvP, hz0, hz1⟩
  rcases (mem_polyhedron_iff_nonneg.mp hvP) with
    ⟨hx0, hx1, hy, hyx0, hyx1, hineq⟩
  by_contra hne
  -- A positive `y` would force both integer coordinates to be at least `1`, contradicting the sum bound.
  have hne0 : (0 : ℝ) ≠ v 2 := by
    intro h
    exact hne h.symm
  have hyPos : 0 < v 2 := lt_of_le_of_ne hy hne0
  have hv0Pos : 0 < v 0 := lt_of_lt_of_le hyPos hyx0
  have hv1Pos : 0 < v 1 := lt_of_lt_of_le hyPos hyx1
  rcases hz0 with ⟨z0, hz0⟩
  rcases hz1 with ⟨z1, hz1⟩
  have hz0PosR : 0 < (z0 : ℝ) := by
    simpa [hz0] using hv0Pos
  have hz1PosR : 0 < (z1 : ℝ) := by
    simpa [hz1] using hv1Pos
  have hz0Pos : 0 < z0 := by
    exact_mod_cast hz0PosR
  have hz1Pos : 0 < z1 := by
    exact_mod_cast hz1PosR
  have hz0One : (1 : ℤ) ≤ z0 := by
    omega
  have hz1One : (1 : ℤ) ≤ z1 := by
    omega
  have hz0OneR : (1 : ℝ) ≤ (z0 : ℝ) := by
    exact_mod_cast hz0One
  have hz1OneR : (1 : ℝ) ≤ (z1 : ℝ) := by
    exact_mod_cast hz1One
  linarith

/-- The witness point `((1 / 2), (1 / 2), (1 / 2) / 3^k)` remains in the `k`-fold mixed split
closure of the simplex relative to `I = {x₁, x₂}`. -/
theorem witness_mem_iteratedSplitClosure
    (k : ℕ) :
    ![(1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ) / (3 : ℝ) ^ k] ∈
      iteratedSplitClosure k := by
  let w : ℕ → Fin 3 → ℝ :=
    fun n ↦ ![(1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ) / (3 : ℝ) ^ n]
  suffices hw : ∀ n : ℕ, w n ∈ iteratedSplitClosure n by
    simpa [w] using hw k
  intro n
  induction n with
  | zero =>
      -- The initial witness is the top vertex `C` of the simplex `P`.
      rw [iteratedSplitClosure_zero]
      exact mem_polyhedron_iff_nonneg.mpr (by norm_num [w, Matrix.cons_val_two])
  | succ n ih =>
      let mid : Fin 3 → ℝ := ![(1 / 2 : ℝ), (1 / 2 : ℝ), 0]
      let o : Fin 3 → ℝ := ![0, 0, 0]
      let e1 : Fin 3 → ℝ := ![1, 0, 0]
      let e2 : Fin 3 → ℝ := ![0, 1, 0]
      let a : Fin 3 → ℝ := ![2, 0, 0]
      let b : Fin 3 → ℝ := ![0, 2, 0]
      let t : ℝ := (1 / 2 : ℝ) / (3 : ℝ) ^ n
      let cA : Fin 3 → ℝ := ![(1 : ℝ), (1 / 3 : ℝ), (2 / 3 : ℝ) * t]
      let cB : Fin 3 → ℝ := ![(1 / 3 : ℝ), (1 : ℝ), (2 / 3 : ℝ) * t]
      let dA : Fin 3 → ℝ := ![0, (2 / 3 : ℝ), 0]
      let dB : Fin 3 → ℝ := ![(2 / 3 : ℝ), 0, 0]
      have hConvex : Convex ℝ (iteratedSplitClosure n) := by
        simpa only [iteratedSplitClosure, polyhedron] using
          IntegerCoordinateSet.convex_iterate_splitClosure (↑integerIndices : Set (Fin 3))
            (convex_primal_feasible_region constraintMatrix rhs) n
      have he1Mixed : e1 ∈ mixedIntegerSet := by
        simpa [e1] using
          planePoint_mem_mixedIntegerSet (x1 := 1) (x2 := 0) (by omega) (by omega)
            (by omega)
      have he2Mixed : e2 ∈ mixedIntegerSet := by
        simpa [e2] using
          planePoint_mem_mixedIntegerSet (x1 := 0) (x2 := 1) (by omega) (by omega)
            (by omega)
      have hoMixed : o ∈ mixedIntegerSet := by
        simpa [o] using
          planePoint_mem_mixedIntegerSet (x1 := 0) (x2 := 0) (by omega) (by omega)
            (by omega)
      have haMixed : a ∈ mixedIntegerSet := by
        simpa [a] using
          planePoint_mem_mixedIntegerSet (x1 := 2) (x2 := 0) (by omega) (by omega)
            (by omega)
      have hbMixed : b ∈ mixedIntegerSet := by
        simpa [b] using
          planePoint_mem_mixedIntegerSet (x1 := 0) (x2 := 2) (by omega) (by omega)
            (by omega)
      have huMixed : ![(1 : ℝ), (1 : ℝ), 0] ∈ mixedIntegerSet := by
        simpa using
          planePoint_mem_mixedIntegerSet (x1 := 1) (x2 := 1) (by omega) (by omega)
            (by omega)
      have he1 : e1 ∈ iteratedSplitClosure n :=
        mem_iteratedSplitClosure_of_mem_mixedIntegerSet he1Mixed n
      have he2 : e2 ∈ iteratedSplitClosure n :=
        mem_iteratedSplitClosure_of_mem_mixedIntegerSet he2Mixed n
      have ho : o ∈ iteratedSplitClosure n :=
        mem_iteratedSplitClosure_of_mem_mixedIntegerSet hoMixed n
      have ha : a ∈ iteratedSplitClosure n :=
        mem_iteratedSplitClosure_of_mem_mixedIntegerSet haMixed n
      have hb : b ∈ iteratedSplitClosure n :=
        mem_iteratedSplitClosure_of_mem_mixedIntegerSet hbMixed n
      have hpow : (3 : ℝ) ^ n ≠ 0 := by
        positivity
      have hwt : w n = ![(1 / 2 : ℝ), (1 / 2 : ℝ), t] := by
        simp [w, t]
      have hwsuccZ : (1 / 2 : ℝ) / (3 : ℝ) ^ (n + 1) = t / 3 := by
        dsimp [t]
        rw [pow_succ]
        field_simp [hpow]
      have hwsucc : w (n + 1) = ![(1 / 2 : ℝ), (1 / 2 : ℝ), t / 3] := by
        ext i
        fin_cases i
        · simp [w]
        · simp [w]
        · simpa [w] using hwsuccZ
      have hmid_eq : mid = midpoint ℝ e1 e2 := by
        ext i; fin_cases i <;> simp [mid, e1, e2, midpoint_eq_smul_add, invOf_eq_inv, one_div]
      have hw_line : w (n + 1) = AffineMap.lineMap mid (w n) (1 / 3 : ℝ) := by
        ext i
        fin_cases i
        · norm_num [mid, hwt, hwsucc, AffineMap.lineMap_apply_module]
        · norm_num [mid, hwt, hwsucc, AffineMap.lineMap_apply_module]
        · have hthird : t / 3 = (1 / 3 : ℝ) * t := by ring
          simpa [mid, hwt, hwsucc, AffineMap.lineMap_apply_module] using hthird
      have hcA_line : cA = AffineMap.lineMap (w n) a (1 / 3 : ℝ) := by
        ext i
        fin_cases i
        · norm_num [cA, a, hwt, AffineMap.lineMap_apply_module]
        · norm_num [cA, a, hwt, AffineMap.lineMap_apply_module]
        · have hthird : (2 / 3 : ℝ) * t = (1 - (1 / 3 : ℝ)) * t + (1 / 3 : ℝ) * 0 := by
            ring
          simpa [cA, a, hwt, AffineMap.lineMap_apply_module] using hthird
      have hcB_line : cB = AffineMap.lineMap (w n) b (1 / 3 : ℝ) := by
        ext i
        fin_cases i
        · norm_num [cB, b, hwt, AffineMap.lineMap_apply_module]
        · norm_num [cB, b, hwt, AffineMap.lineMap_apply_module]
        · have hthird : (2 / 3 : ℝ) * t = (1 - (1 / 3 : ℝ)) * t + (1 / 3 : ℝ) * 0 := by
            ring
          simpa [cB, b, hwt, AffineMap.lineMap_apply_module] using hthird
      have hdA_line : dA = AffineMap.lineMap o b (1 / 3 : ℝ) := by
        ext i
        fin_cases i
        · norm_num [dA, o, b, AffineMap.lineMap_apply_module]
        · norm_num [dA, o, b, AffineMap.lineMap_apply_module]
        · simp [dA, o, b, AffineMap.lineMap_apply_module]
      have hdB_line : dB = AffineMap.lineMap o a (1 / 3 : ℝ) := by
        ext i
        fin_cases i
        · norm_num [dB, o, a, AffineMap.lineMap_apply_module]
        · norm_num [dB, o, a, AffineMap.lineMap_apply_module]
        · simp [dB, o, a, AffineMap.lineMap_apply_module]
      have hw_mid_cA : w (n + 1) = midpoint ℝ dA cA := by
        ext i
        fin_cases i
        · norm_num [dA, cA, hwsucc, midpoint_eq_smul_add, invOf_eq_inv]
        · norm_num [dA, cA, hwsucc, midpoint_eq_smul_add, invOf_eq_inv]
        · have hthird : t / 3 = (1 / 2 : ℝ) * ((2 / 3 : ℝ) * t) := by ring
          simpa [dA, cA, hwsucc, midpoint_eq_smul_add, invOf_eq_inv, one_div] using hthird
      have hw_mid_cB : w (n + 1) = midpoint ℝ dB cB := by
        ext i
        fin_cases i
        · norm_num [dB, cB, hwsucc, midpoint_eq_smul_add, invOf_eq_inv]
        · norm_num [dB, cB, hwsucc, midpoint_eq_smul_add, invOf_eq_inv]
        · have hthird : t / 3 = (1 / 2 : ℝ) * ((2 / 3 : ℝ) * t) := by ring
          simpa [dB, cB, hwsucc, midpoint_eq_smul_add, invOf_eq_inv, one_div] using hthird
      rw [iteratedSplitClosure_succ, IntegerCoordinateSet.mem_splitClosure_iff]
      refine ⟨?_, ?_⟩
      · -- First keep the next witness inside the ambient iterate `P^n`.
        have hmid_mem : mid ∈ iteratedSplitClosure n := by
          rw [hmid_eq]
          exact hConvex.midpoint_mem he1 he2
        simpa [hw_line, AffineMap.lineMap_apply_module] using
          (hConvex hmid_mem ih (by positivity) (by positivity)
            (by norm_num : (1 - (1 / 3 : ℝ)) + (1 / 3 : ℝ) = 1))
      · intro s
        have hSplitConvex :
            Convex ℝ (split_hull (iteratedSplitClosure n) s.π s.π0) := by
          simpa [split_hull] using
            (convex_convexHull ℝ
              (split_branch_lower (iteratedSplitClosure n) s.π s.π0 ∪
                split_branch_upper (iteratedSplitClosure n) s.π s.π0))
        have he1Hull :
            e1 ∈ split_hull (iteratedSplitClosure n) s.π s.π0 :=
          s.mem_split_hull_of_integral_coordinates he1
            (integral_on_integerIndices ⟨1, by simp [e1]⟩ ⟨0, by simp [e1]⟩)
        have he2Hull :
            e2 ∈ split_hull (iteratedSplitClosure n) s.π s.π0 :=
          s.mem_split_hull_of_integral_coordinates he2
            (integral_on_integerIndices ⟨0, by simp [e2]⟩ ⟨1, by simp [e2]⟩)
        have hoHull :
            o ∈ split_hull (iteratedSplitClosure n) s.π s.π0 :=
          s.mem_split_hull_of_integral_coordinates ho
            (integral_on_integerIndices ⟨0, by simp [o]⟩ ⟨0, by simp [o]⟩)
        have haHull :
            a ∈ split_hull (iteratedSplitClosure n) s.π s.π0 :=
          s.mem_split_hull_of_integral_coordinates ha
            (integral_on_integerIndices ⟨2, by simp [a]⟩ ⟨0, by simp [a]⟩)
        have hbHull :
            b ∈ split_hull (iteratedSplitClosure n) s.π s.π0 :=
          s.mem_split_hull_of_integral_coordinates hb
            (integral_on_integerIndices ⟨0, by simp [b]⟩ ⟨2, by simp [b]⟩)
        have hmidHull : mid ∈ split_hull (iteratedSplitClosure n) s.π s.π0 := by
          rw [hmid_eq]
          exact hSplitConvex.midpoint_mem he1Hull he2Hull
        have hdAHull : dA ∈ split_hull (iteratedSplitClosure n) s.π s.π0 := by
          simpa [hdA_line, AffineMap.lineMap_apply_module] using
            (hSplitConvex hoHull hbHull (by positivity) (by positivity)
              (by norm_num : (1 - (1 / 3 : ℝ)) + (1 / 3 : ℝ) = 1))
        have hdBHull : dB ∈ split_hull (iteratedSplitClosure n) s.π s.π0 := by
          simpa [hdB_line, AffineMap.lineMap_apply_module] using
            (hSplitConvex hoHull haHull (by positivity) (by positivity)
              (by norm_num : (1 - (1 / 3 : ℝ)) + (1 / 3 : ℝ) = 1))
        have hsplitW : Int.realDotProduct s.π (w n) = ((s.π 0 : ℝ) + (s.π 1 : ℝ)) / 2 := by
          rw [splitDot_eq (s := s)]
          simp [hwt]
          ring
        by_cases hLower : Int.realDotProduct s.π (w n) ≤ (s.π0 : ℝ)
        · -- If the current witness already lies on the lower side, the segment to the base midpoint
          -- keeps the next witness inside the split hull.
          have hwHull :
              w n ∈ split_hull (iteratedSplitClosure n) s.π s.π0 := by
            simpa [split_hull] using
              (subset_convexHull ℝ
                (split_branch_lower (iteratedSplitClosure n) s.π s.π0 ∪
                  split_branch_upper (iteratedSplitClosure n) s.π s.π0)
                (Or.inl ((mem_split_branch_lower_iff).2 ⟨ih, hLower⟩)))
          simpa [hw_line, AffineMap.lineMap_apply_module] using
            (hSplitConvex hmidHull hwHull (by positivity) (by positivity)
              (by norm_num : (1 - (1 / 3 : ℝ)) + (1 / 3 : ℝ) = 1))
        · by_cases hUpper : (s.π0 : ℝ) + 1 ≤ Int.realDotProduct s.π (w n)
          · -- The upper-side case is symmetric to the lower-side case.
            have hwHull :
                w n ∈ split_hull (iteratedSplitClosure n) s.π s.π0 := by
              simpa [split_hull] using
                (subset_convexHull ℝ
                  (split_branch_lower (iteratedSplitClosure n) s.π s.π0 ∪
                    split_branch_upper (iteratedSplitClosure n) s.π s.π0)
                  (Or.inr ((mem_split_branch_upper_iff).2 ⟨ih, hUpper⟩)))
            simpa [hw_line, AffineMap.lineMap_apply_module] using
              (hSplitConvex hmidHull hwHull (by positivity) (by positivity)
                (by norm_num : (1 - (1 / 3 : ℝ)) + (1 / 3 : ℝ) = 1))
          · -- In the strip case, one of the two edge points `cA` or `cB` survives the split.
            have hgt : (s.π0 : ℝ) < Int.realDotProduct s.π (w n) := lt_of_not_ge hLower
            have hlt : Int.realDotProduct s.π (w n) < (s.π0 : ℝ) + 1 := lt_of_not_ge hUpper
            have hsumLowerR : (2 * s.π0 : ℝ) < (s.π 0 : ℝ) + (s.π 1 : ℝ) := by
              nlinarith [hgt, hsplitW]
            have hsumUpperR : (s.π 0 : ℝ) + (s.π 1 : ℝ) < (2 * s.π0 + 2 : ℝ) := by
              nlinarith [hlt, hsplitW]
            have hsumLower : 2 * s.π0 < s.π 0 + s.π 1 := by
              exact_mod_cast hsumLowerR
            have hsumUpper : s.π 0 + s.π 1 < 2 * s.π0 + 2 := by
              exact_mod_cast hsumUpperR
            have hsum : s.π 0 + s.π 1 = 2 * s.π0 + 1 := by
              omega
            have hcA_mem : cA ∈ iteratedSplitClosure n := by
              simpa [hcA_line, AffineMap.lineMap_apply_module] using
                (hConvex ih ha (by positivity) (by positivity)
                  (by norm_num : (1 - (1 / 3 : ℝ)) + (1 / 3 : ℝ) = 1))
            have hcB_mem : cB ∈ iteratedSplitClosure n := by
              simpa [hcB_line, AffineMap.lineMap_apply_module] using
                (hConvex ih hb (by positivity) (by positivity)
                  (by norm_num : (1 - (1 / 3 : ℝ)) + (1 / 3 : ℝ) = 1))
            have hsplitCA : Int.realDotProduct s.π cA = (s.π 0 : ℝ) + (s.π 1 : ℝ) / 3 := by
              rw [splitDot_eq (s := s)]
              simp [cA]
              ring
            have hsplitCB : Int.realDotProduct s.π cB = (s.π 0 : ℝ) / 3 + (s.π 1 : ℝ) := by
              rw [splitDot_eq (s := s)]
              simp [cB]
              ring
            by_cases haLower : s.π 0 ≤ s.π0
            · have hbUpper : s.π0 + 1 ≤ s.π 1 := by
                omega
              by_cases hpi0Nonneg : 0 ≤ s.π0
              · have hrUpper : s.π0 + 1 ≤ s.π 0 + s.π 1 := by
                  omega
                have hbUpperR : (s.π0 : ℝ) + 1 ≤ (s.π 1 : ℝ) := by
                  exact_mod_cast hbUpper
                have hrUpperR : (s.π0 : ℝ) + 1 ≤ ((s.π 0 + s.π 1 : ℤ) : ℝ) := by
                  exact_mod_cast hrUpper
                rw [Int.cast_add] at hrUpperR
                have hcBUpper :
                    (s.π0 : ℝ) + 1 ≤ Int.realDotProduct s.π cB := by
                  rw [hsplitCB]
                  nlinarith [hbUpperR, hrUpperR]
                have hcBHull :
                    cB ∈ split_hull (iteratedSplitClosure n) s.π s.π0 := by
                  simpa [split_hull] using
                    (subset_convexHull ℝ
                      (split_branch_lower (iteratedSplitClosure n) s.π s.π0 ∪
                        split_branch_upper (iteratedSplitClosure n) s.π s.π0)
                      (Or.inr ((mem_split_branch_upper_iff).2 ⟨hcB_mem, hcBUpper⟩)))
                rw [hw_mid_cB]
                exact hSplitConvex.midpoint_mem hdBHull hcBHull
              · have hrLower : s.π 0 + s.π 1 ≤ s.π0 := by
                  omega
                have haLowerR : (s.π 0 : ℝ) ≤ (s.π0 : ℝ) := by
                  exact_mod_cast haLower
                have hrLowerR : ((s.π 0 + s.π 1 : ℤ) : ℝ) ≤ (s.π0 : ℝ) := by
                  exact_mod_cast hrLower
                rw [Int.cast_add] at hrLowerR
                have hcALower :
                    Int.realDotProduct s.π cA ≤ (s.π0 : ℝ) := by
                  rw [hsplitCA]
                  nlinarith [haLowerR, hrLowerR]
                have hcAHull :
                    cA ∈ split_hull (iteratedSplitClosure n) s.π s.π0 := by
                  simpa [split_hull] using
                    (subset_convexHull ℝ
                      (split_branch_lower (iteratedSplitClosure n) s.π s.π0 ∪
                        split_branch_upper (iteratedSplitClosure n) s.π s.π0)
                      (Or.inl ((mem_split_branch_lower_iff).2 ⟨hcA_mem, hcALower⟩)))
                rw [hw_mid_cA]
                exact hSplitConvex.midpoint_mem hdAHull hcAHull
            · have haUpper : s.π0 + 1 ≤ s.π 0 := by
                omega
              have hbLower : s.π 1 ≤ s.π0 := by
                omega
              by_cases hpi0Nonneg : 0 ≤ s.π0
              · have hrUpper : s.π0 + 1 ≤ s.π 0 + s.π 1 := by
                  omega
                have haUpperR : (s.π0 : ℝ) + 1 ≤ (s.π 0 : ℝ) := by
                  exact_mod_cast haUpper
                have hrUpperR : (s.π0 : ℝ) + 1 ≤ ((s.π 0 + s.π 1 : ℤ) : ℝ) := by
                  exact_mod_cast hrUpper
                rw [Int.cast_add] at hrUpperR
                have hcAUpper :
                    (s.π0 : ℝ) + 1 ≤ Int.realDotProduct s.π cA := by
                  rw [hsplitCA]
                  nlinarith [haUpperR, hrUpperR]
                have hcAHull :
                    cA ∈ split_hull (iteratedSplitClosure n) s.π s.π0 := by
                  simpa [split_hull] using
                    (subset_convexHull ℝ
                      (split_branch_lower (iteratedSplitClosure n) s.π s.π0 ∪
                        split_branch_upper (iteratedSplitClosure n) s.π s.π0)
                      (Or.inr ((mem_split_branch_upper_iff).2 ⟨hcA_mem, hcAUpper⟩)))
                rw [hw_mid_cA]
                exact hSplitConvex.midpoint_mem hdAHull hcAHull
              · have hrLower : s.π 0 + s.π 1 ≤ s.π0 := by
                  omega
                have hbLowerR : (s.π 1 : ℝ) ≤ (s.π0 : ℝ) := by
                  exact_mod_cast hbLower
                have hrLowerR : ((s.π 0 + s.π 1 : ℤ) : ℝ) ≤ (s.π0 : ℝ) := by
                  exact_mod_cast hrLower
                rw [Int.cast_add] at hrLowerR
                have hcBLower :
                    Int.realDotProduct s.π cB ≤ (s.π0 : ℝ) := by
                  rw [hsplitCB]
                  nlinarith [hbLowerR, hrLowerR]
                have hcBHull :
                    cB ∈ split_hull (iteratedSplitClosure n) s.π s.π0 := by
                  simpa [split_hull] using
                    (subset_convexHull ℝ
                      (split_branch_lower (iteratedSplitClosure n) s.π s.π0 ∪
                        split_branch_upper (iteratedSplitClosure n) s.π s.π0)
                      (Or.inl ((mem_split_branch_lower_iff).2 ⟨hcB_mem, hcBLower⟩)))
                rw [hw_mid_cB]
                exact hSplitConvex.midpoint_mem hdBHull hcBHull

/-- The convex hull of the mixed-integer points of the simplex lies in the plane `y = 0`. -/
theorem convexHull_mixedIntegerSet_subset_y_eq_zero :
    convexHull ℝ mixedIntegerSet ⊆
      {v : Fin 3 → ℝ | v 2 = 0} := by
  -- Every generator of the mixed-integer hull already lies in the plane `y = 0`.
  refine convexHull_min ?_ ?_
  · intro v hv
    simpa using y_eq_zero_of_mem_mixedIntegerSet hv
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    -- The third coordinate of a convex combination depends only on the third coordinates.
    simp [Pi.add_apply, Pi.smul_apply, hx, hy]

/-- For the simplex
`P = {(x₁, x₂, y) ∈ ℝ³_+ | y ≤ x₁, y ≤ x₂, x₁ + x₂ + 2 y ≤ 2}` and the mixed-integer set
`S = {(x₁, x₂, y) ∈ ℤ²_+ × ℝ_+ | y ≤ x₁, y ≤ x₂, x₁ + x₂ + 2 y ≤ 2}`, every positive iterated
mixed split closure `P^k` relative to `I = {x₁, x₂}` is still strictly larger than `conv(S)`. -/
theorem iteratedSplitClosure_ne_convexHull_mixedIntegerSet
    (k : ℕ)
    (hk : 0 < k) :
    iteratedSplitClosure k ≠ convexHull ℝ mixedIntegerSet := by
  have _ := hk
  intro hEq
  let w : Fin 3 → ℝ :=
    ![(1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ) / (3 : ℝ) ^ k]
  have hwClosure : w ∈ iteratedSplitClosure k := by
    simpa [w] using witness_mem_iteratedSplitClosure k
  have hwHull : w ∈ convexHull ℝ mixedIntegerSet := by
    simpa [hEq] using hwClosure
  have hwZero : w 2 = 0 := convexHull_mixedIntegerSet_subset_y_eq_zero hwHull
  -- The witness always has positive `y`-coordinate, so it cannot lie in the mixed-integer hull.
  have hwPos : 0 < w 2 := by
    change 0 < (1 / 2 : ℝ) / (3 : ℝ) ^ k
    positivity
  exact hwPos.ne' hwZero

/-- For every positive `k`, the convex hull of the mixed-integer set is strictly contained
in the `k`-fold split closure of the simplex relative to `I = {x₁, x₂}`. -/
theorem convexHull_mixedIntegerSet_ssubset_iteratedSplitClosure
    (k : ℕ)
    (hk : 0 < k) :
    convexHull ℝ mixedIntegerSet ⊂ iteratedSplitClosure k := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨convexHull_min ?_ ?_, (iteratedSplitClosure_ne_convexHull_mixedIntegerSet k hk).symm⟩
  · intro v hv
    exact mem_iteratedSplitClosure_of_mem_mixedIntegerSet hv k
  · simpa only [iteratedSplitClosure, polyhedron] using
      IntegerCoordinateSet.convex_iterate_splitClosure (↑integerIndices : Set (Fin 3))
        (convex_primal_feasible_region constraintMatrix rhs) k

/-- The inequality `y ≤ 0` has no finite mixed split rank for the simplex with integer
coordinates `{x₁, x₂}` and continuous coordinate `y`. -/
theorem y_nonpositive_has_no_finite_split_rank
    (k : ℕ) :
    ¬ is_split_rank_of_inequality
        (IntegerCoordinateSet.splitClosure integerIndices)
        polyhedron
        mixedIntegerSet
        ![(0 : ℝ), 0, 1]
        0
        k := by
  intro hk
  let w : Fin 3 → ℝ := ![(1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ) / (3 : ℝ) ^ k]
  have hw_mem :
      w ∈
        (IntegerCoordinateSet.splitClosure integerIndices)^[k]
          polyhedron := by
    simpa [w, iteratedSplitClosure] using
      witness_mem_iteratedSplitClosure k
  have hvalid : (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) ⬝ᵥ w ≤ 0 :=
    is_valid_inequality_iff.mp hk.valid_on_iterate hw_mem
  have hdot : (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) ⬝ᵥ w = (1 / 2 : ℝ) / (3 : ℝ) ^ k := by
    simp [w, dotProduct, Fin.sum_univ_three]
  have hpos : 0 < (1 / 2 : ℝ) / (3 : ℝ) ^ k := by
    positivity
  rw [hdot] at hvalid
  linarith

end ReasLib.Optimization.IntegerProgramming.SplitSimplex
