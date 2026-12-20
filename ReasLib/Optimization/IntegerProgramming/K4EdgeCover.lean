/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Integral
public import ReasLib.Optimization.IntegerProgramming.NonnegativePolyhedron
public import ReasLib.Optimization.IntegerProgramming.TotalDualIntegrality
public import ReasLib.Optimization.LinearProgramming
public import Mathlib.LinearAlgebra.Matrix.Notation
import ReasLib.Analysis.Convex.MatrixPolyhedron.ActiveRows
import ReasLib.Analysis.Convex.MatrixPolyhedron.Vertex
import ReasLib.Optimization.IntegerProgramming.IntegralPolyhedron
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The nonnegative edge-cover polyhedron of the complete graph `K₄` is integral.
Its stacked rational inequality presentation fails total dual integrality. -/

public section

open scoped BigOperators Matrix

namespace ReasLib.Optimization.IntegerProgramming.K4EdgeCover

/-- The `4 × 6` vertex–edge incidence matrix of `K₄` in edge order
`01, 02, 12, 03, 13, 23`. -/
@[expose] def incidenceMatrix : Matrix (Fin 4) (Fin 6) ℤ :=
  !![(1 : ℤ), 1, 0, 1, 0, 0;
    1, 0, 1, 0, 1, 0;
    0, 1, 1, 0, 0, 1;
    0, 0, 0, 1, 1, 1]

/-- The four unit covering demands for the vertices of `K₄`. -/
@[expose] def coverRhs : Fin 4 → ℤ :=
  ![(1 : ℤ), 1, 1, 1]

/-- The canonical `≤`-system matrix encoding the covering constraints `A x ≥ 1` and the
nonnegativity constraints `x ≥ 0`. -/
@[expose] def constraintMatrix : Matrix (Fin (4 + 6)) (Fin 6) ℚ :=
  !![(-1 : ℚ), -1, 0, -1, 0, 0;
    -1, 0, -1, 0, -1, 0;
    0, -1, -1, 0, 0, -1;
    0, 0, 0, -1, -1, -1;
    -1, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0;
    0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, -1]

/-- The canonical `≤`-system right-hand side encoding `A x ≥ 1` and `x ≥ 0`. -/
@[expose] def constraintRhs : Fin (4 + 6) → ℚ :=
  ![(-1 : ℚ), -1, -1, -1, 0, 0, 0, 0, 0, 0]

/-- The nonnegative edge-cover polyhedron `{x ≥ 0 : A x ≥ 1}` of `K₄`. -/
@[expose] def polyhedron : Set (Fin 6 → ℝ) :=
  {x |
    (incidenceMatrix.map (Int.castRingHom ℝ)) *ᵥ x ≥ (Int.cast ∘ coverRhs) ∧
      0 ≤ x}

/-- Membership in `polyhedron` is exactly the covering system `x ≥ 0`, `A x ≥ 1`. -/
theorem mem_polyhedron_iff
    (x : Fin 6 → ℝ) :
    x ∈ polyhedron ↔
      (incidenceMatrix.map (Int.castRingHom ℝ)) *ᵥ x ≥ (Int.cast ∘ coverRhs) ∧
        0 ≤ x :=
  Iff.rfl

/-- Explicit expansion of a `Fin 9` sum. -/
private lemma sum_univ_nine
    {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ]
  simp [Fin.sum_univ_eight, add_assoc]

/-- Explicit expansion of a `Fin 10` sum. -/
private lemma sum_univ_ten
    {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ]
  simp [sum_univ_nine, add_assoc]

/-- The displayed `4 × 6` covering matrix evaluates on a vector `x` to
the four explicit covering left-hand sides. -/
lemma incidenceMatrix_mulVec
    (x : Fin 6 → ℝ) :
    (incidenceMatrix.map (Int.castRingHom ℝ)) *ᵥ x =
      ![x 0 + x 1 + x 3, x 0 + x 2 + x 4, x 1 + x 2 + x 5, x 3 + x 4 + x 5] := by
  ext i
  fin_cases i
  · simpa [incidenceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [incidenceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [incidenceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [incidenceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]

/-- The stacked `≤`-system matrix evaluates on a vector `x` to the ten
explicit covering and nonnegativity left-hand sides. -/
lemma constraintMatrix_mulVec
    (x : Fin 6 → ℝ) :
    (constraintMatrix.map (Rat.castHom ℝ)) *ᵥ x =
      ![-(x 0 + x 1 + x 3), -(x 0 + x 2 + x 4), -(x 1 + x 2 + x 5), -(x 3 + x 4 + x 5),
        -x 0, -x 1, -x 2, -x 3, -x 4, -x 5] := by
  -- Evaluate the fixed `10 × 6` matrix row by row once, so later proofs can rewrite cleanly.
  ext i
  fin_cases i
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      add_assoc, add_left_comm, add_comm]

/-- The dual row vector `y` applied to the stacked constraint matrix
produces the six explicit column equations used in the dual system. -/
lemma vecMul_constraintMatrix
    (y : Fin 10 → ℝ) :
    y ᵥ* (constraintMatrix.map (Rat.castHom ℝ)) =
      ![-(y 0 + y 1 + y 4), -(y 0 + y 2 + y 5), -(y 1 + y 2 + y 6), -(y 0 + y 3 + y 7),
        -(y 1 + y 3 + y 8), -(y 2 + y 3 + y 9)] := by
  -- The fixed column formulas are proved once by extensionality over `Fin 6`.
  ext j
  fin_cases j
  · simpa [constraintMatrix, Matrix.vecMul, dotProduct, sum_univ_ten,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.vecMul, dotProduct, sum_univ_ten,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.vecMul, dotProduct, sum_univ_ten,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.vecMul, dotProduct, sum_univ_ten,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.vecMul, dotProduct, sum_univ_ten,
      add_assoc, add_left_comm, add_comm]
  · simpa [constraintMatrix, Matrix.vecMul, dotProduct, sum_univ_ten,
      add_assoc, add_left_comm, add_comm]

/-- The dual objective against the stacked right-hand side is exactly
the negative sum of the four covering variables. -/
lemma constraintRhs_dot
    (y : Fin 10 → ℝ) :
    y ⬝ᵥ (fun i ↦ (constraintRhs i : ℝ)) = -(y 0 + y 1 + y 2 + y 3) := by
  -- Only the first four right-hand-side coordinates are nonzero.
  simpa [dotProduct, constraintRhs, sum_univ_ten,
    add_assoc, add_left_comm, add_comm]

/-- The edge-cover polyhedron is the feasible region of the rational `≤`-system
with coefficient blocks `-A` and `-I`. -/
theorem polyhedron_eq_rational_matrix_polyhedron :
    polyhedron =
      rational_matrix_polyhedron constraintMatrix constraintRhs := by
  -- Rewrite the stacked system once into the ten scalar covering and nonnegativity inequalities.
  ext x
  constructor
  · intro hx
    rw [mem_polyhedron_iff] at hx
    rw [mem_rational_matrix_polyhedron, constraintMatrix_mulVec]
    rw [incidenceMatrix_mulVec] at hx
    rcases hx with ⟨hcover, hnonneg⟩
    intro i
    fin_cases i
    · simpa [coverRhs, constraintRhs] using neg_le_neg (hcover 0)
    · simpa [coverRhs, constraintRhs] using neg_le_neg (hcover 1)
    · simpa [coverRhs, constraintRhs] using neg_le_neg (hcover 2)
    · simpa [coverRhs, constraintRhs] using neg_le_neg (hcover 3)
    · simpa [constraintRhs] using neg_nonpos.mpr (hnonneg 0)
    · simpa [constraintRhs] using neg_nonpos.mpr (hnonneg 1)
    · simpa [constraintRhs] using neg_nonpos.mpr (hnonneg 2)
    · simpa [constraintRhs] using neg_nonpos.mpr (hnonneg 3)
    · simpa [constraintRhs] using neg_nonpos.mpr (hnonneg 4)
    · simpa [constraintRhs] using neg_nonpos.mpr (hnonneg 5)
  · intro hx
    rw [mem_polyhedron_iff]
    rw [incidenceMatrix_mulVec]
    rw [mem_rational_matrix_polyhedron, constraintMatrix_mulVec] at hx
    constructor
    · intro i
      fin_cases i
      · have h := neg_le_neg (hx 0)
        simpa [coverRhs, constraintRhs] using h
      · have h := neg_le_neg (hx 1)
        simpa [coverRhs, constraintRhs] using h
      · have h := neg_le_neg (hx 2)
        simpa [coverRhs, constraintRhs] using h
      · have h := neg_le_neg (hx 3)
        simpa [coverRhs, constraintRhs] using h
    · intro j
      fin_cases j
      · have h := neg_le_neg (hx 4)
        simpa [constraintRhs] using h
      · have h := neg_le_neg (hx 5)
        simpa [constraintRhs] using h
      · have h := neg_le_neg (hx 6)
        simpa [constraintRhs] using h
      · have h := neg_le_neg (hx 7)
        simpa [constraintRhs] using h
      · have h := neg_le_neg (hx 8)
        simpa [constraintRhs] using h
      · have h := neg_le_neg (hx 9)
        simpa [constraintRhs] using h

/-- The covering polyhedron is the nonnegative matrix polyhedron for
the negated covering system `-A x ≤ -1`. -/
theorem polyhedron_eq_nonnegative_matrix_polyhedron :
    polyhedron =
      nonnegative_matrix_polyhedron (-incidenceMatrix) (-coverRhs) := by
  -- Negating the covering rows turns `A x ≥ 1` into the standard `≤`-presentation.
  ext x
  rw [mem_polyhedron_iff]
  constructor
  · rintro ⟨hcover, hnonneg⟩
    refine ⟨?_, hnonneg⟩
    intro i
    fin_cases i
    · simpa [nonnegative_matrix_polyhedron, incidenceMatrix, coverRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc, add_left_comm, add_comm] using
        neg_le_neg (hcover 0)
    · simpa [nonnegative_matrix_polyhedron, incidenceMatrix, coverRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc, add_left_comm, add_comm] using
        neg_le_neg (hcover 1)
    · simpa [nonnegative_matrix_polyhedron, incidenceMatrix, coverRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc, add_left_comm, add_comm] using
        neg_le_neg (hcover 2)
    · simpa [nonnegative_matrix_polyhedron, incidenceMatrix, coverRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc, add_left_comm, add_comm] using
        neg_le_neg (hcover 3)
  · rintro ⟨hcover, hnonneg⟩
    refine ⟨?_, hnonneg⟩
    intro i
    fin_cases i
    · have h := neg_le_neg (hcover 0)
      simpa [nonnegative_matrix_polyhedron, incidenceMatrix, coverRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc, add_left_comm, add_comm] using h
    · have h := neg_le_neg (hcover 1)
      simpa [nonnegative_matrix_polyhedron, incidenceMatrix, coverRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc, add_left_comm, add_comm] using h
    · have h := neg_le_neg (hcover 2)
      simpa [nonnegative_matrix_polyhedron, incidenceMatrix, coverRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc, add_left_comm, add_comm] using h
    · have h := neg_le_neg (hcover 3)
      simpa [nonnegative_matrix_polyhedron, incidenceMatrix, coverRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc, add_left_comm, add_comm] using h

/-- The integral objective with coefficient `-1` on every edge of `K₄`. -/
@[expose] def negOnesObjective : Fin 6 → ℤ :=
  fun _ ↦ -1

/-- For the all-minus-one objective, each primal feasible point has value at
most `-2`, by summing the four covering inequalities. -/
lemma primal_objective_le_negTwo
    {x : Fin 6 → ℝ}
    (hx : x ∈ rational_matrix_polyhedron
      constraintMatrix constraintRhs) :
    ((Int.cast ∘ negOnesObjective) ⬝ᵥ x) ≤ -2 := by
  -- Each edge occurs twice in the sum of the four covering inequalities.
  rw [mem_rational_matrix_polyhedron, constraintMatrix_mulVec] at hx
  have h0 : 1 ≤ x 0 + x 1 + x 3 := by
    simpa [constraintRhs] using neg_le_neg (hx 0)
  have h1 : 1 ≤ x 0 + x 2 + x 4 := by
    simpa [constraintRhs] using neg_le_neg (hx 1)
  have h2 : 1 ≤ x 1 + x 2 + x 5 := by
    simpa [constraintRhs] using neg_le_neg (hx 2)
  have h3 : 1 ≤ x 3 + x 4 + x 5 := by
    simpa [constraintRhs] using neg_le_neg (hx 3)
  have hsum : 2 ≤ x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
    linarith
  -- Normalize the objective to the negative total edge weight and finish with the summed bound.
  have hobj :
      ((Int.cast ∘ negOnesObjective) ⬝ᵥ x) =
        -(x 0 + x 1 + x 2 + x 3 + x 4 + x 5) := by
    simp [negOnesObjective, dotProduct, Fin.sum_univ_six,
      add_assoc, add_comm]
  rw [hobj]
  linarith

/-- Dual feasibility for the objective `c = -𝟙` is exactly the
`K₄`-stable-set system `u_i + u_j + z_e = 1` together with coordinatewise nonnegativity. -/
lemma mem_dual_feasible_region_negOnes_iff
    {y : Fin 10 → ℝ} :
    y ∈ LinearProgramming.rational_dual_feasible_region
      constraintMatrix negOnesObjective ↔
      0 ≤ y ∧
        y 0 + y 1 + y 4 = 1 ∧
        y 0 + y 2 + y 5 = 1 ∧
        y 1 + y 2 + y 6 = 1 ∧
        y 0 + y 3 + y 7 = 1 ∧
        y 1 + y 3 + y 8 = 1 ∧
        y 2 + y 3 + y 9 = 1 := by
  -- Rewrite the six dual column equations into the scalar equations for the edge multipliers.
  rw [LinearProgramming.mem_rational_dual_feasible_region_iff, vecMul_constraintMatrix]
  constructor
  · rintro ⟨hyEq, hyNonneg⟩
    have h0 : y 0 + y 1 + y 4 = 1 := by
      have h := congrArg (fun v ↦ v 0) hyEq
      simpa [negOnesObjective] using neg_eq_iff_eq_neg.mp h
    have h1 : y 0 + y 2 + y 5 = 1 := by
      have h := congrArg (fun v ↦ v 1) hyEq
      simpa [negOnesObjective] using neg_eq_iff_eq_neg.mp h
    have h2 : y 1 + y 2 + y 6 = 1 := by
      have h := congrArg (fun v ↦ v 2) hyEq
      simpa [negOnesObjective] using neg_eq_iff_eq_neg.mp h
    have h3 : y 0 + y 3 + y 7 = 1 := by
      have h := congrArg (fun v ↦ v 3) hyEq
      simpa [negOnesObjective] using neg_eq_iff_eq_neg.mp h
    have h4 : y 1 + y 3 + y 8 = 1 := by
      have h := congrArg (fun v ↦ v 4) hyEq
      simpa [negOnesObjective] using neg_eq_iff_eq_neg.mp h
    have h5 : y 2 + y 3 + y 9 = 1 := by
      have h := congrArg (fun v ↦ v 5) hyEq
      simpa [negOnesObjective] using neg_eq_iff_eq_neg.mp h
    exact ⟨hyNonneg, h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨hyNonneg, h0, h1, h2, h3, h4, h5⟩
    refine ⟨?_, hyNonneg⟩
    ext j
    fin_cases j
    · have : -(y 0 + y 1 + y 4) = (-1 : ℝ) := by linarith
      simpa [negOnesObjective] using this
    · have : -(y 0 + y 2 + y 5) = (-1 : ℝ) := by linarith
      simpa [negOnesObjective] using this
    · have : -(y 1 + y 2 + y 6) = (-1 : ℝ) := by linarith
      simpa [negOnesObjective] using this
    · have : -(y 0 + y 3 + y 7) = (-1 : ℝ) := by linarith
      simpa [negOnesObjective] using this
    · have : -(y 1 + y 3 + y 8) = (-1 : ℝ) := by linarith
      simpa [negOnesObjective] using this
    · have : -(y 2 + y 3 + y 9) = (-1 : ℝ) := by linarith
      simpa [negOnesObjective] using this

/-- Every lineality direction of a nonempty subset of the edge-cover polyhedron
is zero, since a nonzero coordinate can be translated below zero. -/
private lemma eq_zero_of_mem_linealitySpace_of_subset
    {F : Set (Fin 6 → ℝ)} (hF_subset : F ⊆ polyhedron)
    {r x : Fin 6 → ℝ}
    (hr : r ∈ _root_.linealitySpace ℝ F)
    (hx : x ∈ F) :
    r = 0 := by
  -- A nonzero coordinate admits a translate with that coordinate equal to `-1`.
  rw [mem_linealitySpace_iff] at hr
  ext j
  by_contra hne
  let a : ℝ := (-x j - 1) / r j
  have hxaF : x + a • r ∈ F := hr hx a
  have hxa_nonneg : 0 ≤ x j + a * r j := by
    have hxaP : x + a • r ∈ polyhedron := hF_subset hxaF
    have hcoord := (Iff.mp (mem_polyhedron_iff (x + a • r)) hxaP).2 j
    simpa [a, Pi.add_apply, Pi.smul_apply, mul_comm, mul_left_comm, mul_assoc] using hcoord
  have hrj : r j ≠ 0 := by
    simpa using hne
  have hcalc : x j + a * r j = -1 := by
    dsimp [a]
    field_simp [hrj]
    ring
  linarith [hxa_nonneg]

/-- An active nonnegativity row of the stacked system forces the
corresponding coordinate to vanish. -/
private lemma eq_zero_of_active_nonnegativity_row
    {x : Fin 6 → ℝ} {r : Fin 10}
    (hr : 4 ≤ r)
    (hEq :
      ((constraintMatrix.map (Rat.castHom ℝ)) *ᵥ x) r =
        (constraintRhs r : ℝ)) :
    ∃ j : Fin 6, r = ⟨j.1 + 4, by omega⟩ ∧ x j = 0 := by
  -- Evaluate the active row explicitly; rows `4` through `9` are the equations `-x_j = 0`.
  fin_cases r
  · exfalso
    cases hr
  · exfalso
    exact (show ¬ ((4 : Fin 10) ≤ 1) from by decide) hr
  · exfalso
    exact (show ¬ ((4 : Fin 10) ≤ 2) from by decide) hr
  · exfalso
    exact (show ¬ ((4 : Fin 10) ≤ 3) from by decide) hr
  · refine ⟨0, by decide, ?_⟩
    have hEq' := hEq
    rw [constraintMatrix_mulVec] at hEq'
    simpa [constraintRhs] using hEq'
  · refine ⟨1, by decide, ?_⟩
    have hEq' := hEq
    rw [constraintMatrix_mulVec] at hEq'
    simpa [constraintRhs] using hEq'
  · refine ⟨2, by decide, ?_⟩
    have hEq' := hEq
    rw [constraintMatrix_mulVec] at hEq'
    simpa [constraintRhs] using hEq'
  · refine ⟨3, by decide, ?_⟩
    have hEq' := hEq
    rw [constraintMatrix_mulVec] at hEq'
    simpa [constraintRhs] using hEq'
  · refine ⟨4, by decide, ?_⟩
    have hEq' := hEq
    rw [constraintMatrix_mulVec] at hEq'
    simpa [constraintRhs] using hEq'
  · refine ⟨5, by decide, ?_⟩
    have hEq' := hEq
    rw [constraintMatrix_mulVec] at hEq'
    simpa [constraintRhs] using hEq'

/-- Every ambient vertex of the stacked rational presentation has at
least two zero coordinates, because six active independent rows cannot come from only the four
covering inequalities. -/
private lemma extremePoint_has_two_zero_coordinates
    {x : Fin 6 → ℝ}
    (hx :
      x ∈ (rational_matrix_polyhedron
        constraintMatrix constraintRhs).extremePoints ℝ) :
    ∃ i j : Fin 6, i ≠ j ∧ x i = 0 ∧ x j = 0 := by
  have hxP :
      x ∈ rational_matrix_polyhedron
        constraintMatrix constraintRhs :=
    extremePoints_subset hx
  obtain ⟨I, hActive, _hLinInd⟩ :=
    Matrix.exists_independent_active_rows_of_extremePoint
      (constraintMatrix.map (Rat.castHom ℝ))
      (fun i ↦ (constraintRhs i : ℝ))
      hxP hx
  let coverRows : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 ↦ I i < 4)
  have hcoverRows_card : coverRows.card ≤ 4 := by
    let f : coverRows → (Finset.univ : Finset (Fin 4)) := fun i ↦
      ⟨⟨I i.1, (Finset.mem_filter.mp i.2).2⟩, by simp⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply I.injective
      apply Fin.ext
      exact congrArg (fun z ↦ z.1.1) hab
    simpa [coverRows, f] using
      (Finset.card_le_card_of_injective
        (s := coverRows)
        (t := (Finset.univ : Finset (Fin 4)))
        (f := f)
        hf)
  have hpartition :
      coverRows.card +
          (Finset.univ.filter (fun i : Fin 6 ↦ 4 ≤ I i)).card = 6 := by
    simpa [coverRows, Nat.not_lt] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin 6 ↦ I i < 4))
  have hnonnegRows_card : 2 ≤ (Finset.univ.filter (fun i : Fin 6 ↦ 4 ≤ I i)).card := by
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.mp hnonnegRows_card
  have hIa_ge : 4 ≤ I a := (Finset.mem_filter.mp ha).2
  have hIb_ge : 4 ≤ I b := (Finset.mem_filter.mp hb).2
  have hIa_eq :
      ((constraintMatrix.map (Rat.castHom ℝ)) *ᵥ x) (I a) =
        (constraintRhs (I a) : ℝ) :=
    hActive a
  have hIb_eq :
      ((constraintMatrix.map (Rat.castHom ℝ)) *ᵥ x) (I b) =
        (constraintRhs (I b) : ℝ) :=
    hActive b
  rcases eq_zero_of_active_nonnegativity_row hIa_ge hIa_eq with
    ⟨i, hirow, hix⟩
  rcases eq_zero_of_active_nonnegativity_row hIb_ge hIb_eq with
    ⟨j, hjrow, hjx⟩
  have hij : i ≠ j := by
    intro hijEq
    apply hab
    apply I.injective
    rw [hirow, hjrow, hijEq]
  exact ⟨i, j, hij, hix, hjx⟩

/-- Feasibility in the stacked rational presentation is equivalent to the four
covering inequalities and the six nonnegativity inequalities. -/
private lemma mem_rational_presentation_iff
    {x : Fin 6 → ℝ} :
    x ∈ rational_matrix_polyhedron
      constraintMatrix constraintRhs ↔
      1 ≤ x 0 + x 1 + x 3 ∧
        1 ≤ x 0 + x 2 + x 4 ∧
        1 ≤ x 1 + x 2 + x 5 ∧
        1 ≤ x 3 + x 4 + x 5 ∧
        0 ≤ x 0 ∧
        0 ≤ x 1 ∧
        0 ≤ x 2 ∧
        0 ≤ x 3 ∧
        0 ≤ x 4 ∧
        0 ≤ x 5 := by
  rw [mem_rational_matrix_polyhedron, constraintMatrix_mulVec]
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [constraintRhs] using neg_le_neg (hx 0)
    · simpa [constraintRhs] using neg_le_neg (hx 1)
    · simpa [constraintRhs] using neg_le_neg (hx 2)
    · simpa [constraintRhs] using neg_le_neg (hx 3)
    · simpa [constraintRhs] using neg_le_neg (hx 4)
    · simpa [constraintRhs] using neg_le_neg (hx 5)
    · simpa [constraintRhs] using neg_le_neg (hx 6)
    · simpa [constraintRhs] using neg_le_neg (hx 7)
    · simpa [constraintRhs] using neg_le_neg (hx 8)
    · simpa [constraintRhs] using neg_le_neg (hx 9)
  · rintro ⟨h013, h024, h125, h345, h0, h1, h2, h3, h4, h5⟩
    intro r
    fin_cases r
    · simpa [constraintRhs] using neg_le_neg h013
    · simpa [constraintRhs] using neg_le_neg h024
    · simpa [constraintRhs] using neg_le_neg h125
    · simpa [constraintRhs] using neg_le_neg h345
    · simpa [constraintRhs] using neg_nonpos.mpr h0
    · simpa [constraintRhs] using neg_nonpos.mpr h1
    · simpa [constraintRhs] using neg_nonpos.mpr h2
    · simpa [constraintRhs] using neg_nonpos.mpr h3
    · simpa [constraintRhs] using neg_nonpos.mpr h4
    · simpa [constraintRhs] using neg_nonpos.mpr h5

/-- A nonzero symmetric perturbation inside the same polyhedron rules
out extremeness. -/
private lemma notExtreme_of_twoSidedPerturbation
    {x r : Fin 6 → ℝ}
    (hminus :
      x - r ∈ rational_matrix_polyhedron
        constraintMatrix constraintRhs)
    (hplus :
      x + r ∈ rational_matrix_polyhedron
        constraintMatrix constraintRhs)
    (hr : r ≠ 0) :
    x ∉ (rational_matrix_polyhedron
      constraintMatrix constraintRhs).extremePoints ℝ := by
  intro hx
  -- Extremeness forces the perturbed points to coincide with their midpoint.
  have hminus_eq : x - r = x :=
    (mem_extremePoints_iff_left.mp hx).2
      (x - r) hminus (x + r) hplus
      (mem_openSegment_sub_add (𝕜 := ℝ) x r)
  have hr_zero : r = 0 := by
    ext j
    exact sub_eq_self.mp (congrArg (fun p ↦ p j) hminus_eq)
  exact hr hr_zero

/-- The square rational active subsystem cut out by a chosen active-row
injection `I`. -/
private def activeMatrixQ (I : Fin 6 ↪ Fin 10) : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j ↦ constraintMatrix (I i) j

/-- The real coefficient matrix of the subsystem selected by the row embedding `I`. -/
private def activeMatrixR (I : Fin 6 ↪ Fin 10) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j ↦ (constraintMatrix (I i) j : ℝ)

/-- The right-hand side of the rational active subsystem selected by
`I`. -/
private def activeRhsQ (I : Fin 6 ↪ Fin 10) : Fin 6 → ℚ :=
  fun i ↦ constraintRhs (I i)

/-- The real right-hand side of the active subsystem selected by `I`. -/
private def activeRhsR (I : Fin 6 ↪ Fin 10) : Fin 6 → ℝ :=
  fun i ↦ (constraintRhs (I i) : ℝ)

/-- The rational Cramer solution of the active subsystem selected by
`I`. -/
private def activeSystemSolutionQ (I : Fin 6 ↪ Fin 10) : Fin 6 → ℚ :=
  ((activeMatrixQ I).det)⁻¹ •
    (activeMatrixQ I).cramer (activeRhsQ I)

/-- The square rational subsystem selected by a function on `Fin 6`, allowing
repeated rows. -/
private def activeMatrixQOfFun (f : Fin 6 → Fin 10) : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j ↦ constraintMatrix (f i) j

/-- The rational right-hand side selected by the row function `f`. -/
private def activeRhsQOfFun (f : Fin 6 → Fin 10) : Fin 6 → ℚ :=
  fun i ↦ constraintRhs (f i)

/-- The determinant-inverse Cramer expression for the subsystem selected by
the row function `f`. -/
private def activeSystemSolutionQOfFun (f : Fin 6 → Fin 10) : Fin 6 → ℚ :=
  ((activeMatrixQOfFun f).det)⁻¹ •
    (activeMatrixQOfFun f).cramer (activeRhsQOfFun f)

/-- Row independence of the real active subsystem forces the
corresponding rational determinant to be nonzero. -/
private lemma activeMatrixQ_det_ne_zero
    (I : Fin 6 ↪ Fin 10)
    (hLinInd :
      LinearIndependent ℝ (fun i : Fin 6 ↦ activeMatrixR I i)) :
    (activeMatrixQ I).det ≠ 0 := by
  -- Convert the row-independence witness into a matrix unit over `ℝ`, then descend nonvanishing
  -- of the determinant along the rational-to-real coefficient map.
  have hUnitR : IsUnit (activeMatrixR I) :=
    (Matrix.linearIndependent_row_iff_isUnit).mp
      hLinInd
  have hDetUnitR : IsUnit (activeMatrixR I).det :=
    (Matrix.isUnit_iff_isUnit_det (activeMatrixR I)).mp hUnitR
  intro hDetQ
  have hMap :
      ((activeMatrixQ I).det : ℝ) =
        (activeMatrixR I).det := by
    exact RingHom.map_det (Rat.castHom ℝ) (activeMatrixQ I)
  have hDetR : (activeMatrixR I).det = 0 := by
    rw [← hMap, hDetQ]
    norm_num
  exact hDetUnitR.ne_zero hDetR

/-- A rational solution of the active subsystem remains a solution after
coercing every coefficient to `ℝ`. -/
private lemma activeSolution_cast
    (I : Fin 6 ↪ Fin 10) {v : Fin 6 → ℚ}
    (hv :
      activeMatrixQ I *ᵥ v = activeRhsQ I) :
    activeMatrixR I *ᵥ (fun j ↦ (v j : ℝ)) =
      activeRhsR I := by
  -- Map the whole matrix-vector equality through the rational-to-real ring homomorphism.
  ext i
  have hmap := RingHom.map_mulVec (Rat.castHom ℝ) (activeMatrixQ I) v i
  rw [hv] at hmap
  exact hmap.symm

/-- The active equalities and row independence identify a vertex with
the real cast of the rational Cramer solution of the same active subsystem. -/
private lemma activeSystemSolution_eq_vertex
    (I : Fin 6 ↪ Fin 10) {x : Fin 6 → ℝ}
    (hActive :
      ∀ i : Fin 6,
        ((constraintMatrix.map (Rat.castHom ℝ)) *ᵥ x) (I i) =
          (constraintRhs (I i) : ℝ))
    (hLinInd :
      LinearIndependent ℝ (fun i : Fin 6 ↦ activeMatrixR I i)) :
    x = fun j ↦ (activeSystemSolutionQ I j : ℝ) := by
  have hDetQ :
      (activeMatrixQ I).det ≠ 0 :=
    activeMatrixQ_det_ne_zero I hLinInd
  have hActiveVec :
      activeMatrixR I *ᵥ x = activeRhsR I := by
    -- The active equalities show that `x` solves the real subsystem cut out by `I`.
    ext i
    exact hActive i
  have hUnitR : IsUnit (activeMatrixR I) :=
    (Matrix.linearIndependent_row_iff_isUnit).mp
      hLinInd
  have hInj :
      Function.Injective (activeMatrixR I).mulVec :=
    Matrix.mulVec_injective_of_isUnit hUnitR
  have hCandidate :
      activeMatrixQ I *ᵥ activeSystemSolutionQ I =
        activeRhsQ I := by
    -- Cramer's rule computes the unique rational solution of the nonsingular active subsystem.
    calc
      activeMatrixQ I *ᵥ activeSystemSolutionQ I =
          activeMatrixQ I *ᵥ
            (((activeMatrixQ I).det)⁻¹ •
              (activeMatrixQ I).cramer (activeRhsQ I)) := by
        rfl
      _ = ((activeMatrixQ I).det)⁻¹ •
            (activeMatrixQ I *ᵥ
              (activeMatrixQ I).cramer (activeRhsQ I)) := by
        rw [Matrix.mulVec_smul]
      _ = ((activeMatrixQ I).det)⁻¹ •
            ((activeMatrixQ I).det • activeRhsQ I) := by
        rw [Matrix.mulVec_cramer]
      _ = activeRhsQ I := by
        ext i
        simp [Pi.smul_apply, hDetQ]
  have hCandidateR :
      activeMatrixR I *ᵥ
          (fun j ↦ (activeSystemSolutionQ I j : ℝ)) =
        activeRhsR I :=
    activeSolution_cast I hCandidate
  exact hInj (hActiveVec.trans hCandidateR.symm)

/-- Feasibility of a real point transfers back to a rational vector
once the real point is identified with the coordinatewise cast of that vector. -/
private lemma rationalFeasible_of_realCast
    {x : Fin 6 → ℝ} {v : Fin 6 → ℚ}
    (hx :
      x ∈ rational_matrix_polyhedron
        constraintMatrix constraintRhs)
    (hxv : x = fun j ↦ (v j : ℝ)) :
    ∀ r, (constraintMatrix *ᵥ v) r ≤
      constraintRhs r := by
  rw [mem_rational_matrix_polyhedron] at hx
  intro r
  have hxLeReal :
      ((constraintMatrix.map (Rat.castHom ℝ)) *ᵥ
        (fun j ↦ (v j : ℝ))) r ≤
        (constraintRhs r : ℝ) := by
    simpa [hxv] using hx r
  have hmap :
      ((constraintMatrix.map (Rat.castHom ℝ)) *ᵥ
        (fun j ↦ (v j : ℝ))) r =
        ((constraintMatrix *ᵥ v) r : ℝ) := by
    exact (RingHom.map_mulVec (Rat.castHom ℝ) constraintMatrix v r).symm
  rw [hmap] at hxLeReal
  exact_mod_cast hxLeReal

/-- Each of the seven explicit `0,1` edge-cover vectors already belongs
to `integerVectors 6`. -/
private lemma explicitCoverVector_mem_integerVectors
    {x : Fin 6 → ℝ}
    (hx :
      x = ![(1 : ℝ), 0, 0, 0, 0, 1] ∨
        x = ![(0 : ℝ), 1, 0, 0, 1, 0] ∨
        x = ![(0 : ℝ), 0, 1, 1, 0, 0] ∨
        x = ![(1 : ℝ), 1, 0, 1, 0, 0] ∨
        x = ![(1 : ℝ), 0, 1, 0, 1, 0] ∨
        x = ![(0 : ℝ), 1, 1, 0, 0, 1] ∨
        x = ![(0 : ℝ), 0, 0, 1, 1, 1]) :
    x ∈ integerVectors 6 := by
  -- Package the explicit `0,1` vectors as casts of integer incidence vectors.
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (mem_integerVectors_iff).2 ?_
    refine ⟨![(1 : ℤ), 0, 0, 0, 0, 1], ?_⟩
    ext j
    fin_cases j <;> norm_num
  · refine (mem_integerVectors_iff).2 ?_
    refine ⟨![(0 : ℤ), 1, 0, 0, 1, 0], ?_⟩
    ext j
    fin_cases j <;> norm_num
  · refine (mem_integerVectors_iff).2 ?_
    refine ⟨![(0 : ℤ), 0, 1, 1, 0, 0], ?_⟩
    ext j
    fin_cases j <;> norm_num
  · refine (mem_integerVectors_iff).2 ?_
    refine ⟨![(1 : ℤ), 1, 0, 1, 0, 0], ?_⟩
    ext j
    fin_cases j <;> norm_num
  · refine (mem_integerVectors_iff).2 ?_
    refine ⟨![(1 : ℤ), 0, 1, 0, 1, 0], ?_⟩
    ext j
    fin_cases j <;> norm_num
  · refine (mem_integerVectors_iff).2 ?_
    refine ⟨![(0 : ℤ), 1, 1, 0, 0, 1], ?_⟩
    ext j
    fin_cases j <;> norm_num
  · refine (mem_integerVectors_iff).2 ?_
    refine ⟨![(0 : ℤ), 0, 0, 1, 1, 1], ?_⟩
    ext j
    fin_cases j <;> norm_num

/-- Every coordinate of an ambient extreme point is at most `1`,
because a coordinate strictly larger than `1` admits a symmetric one-coordinate perturbation. -/
private lemma coordinate_le_one_of_extremePoint
    {x : Fin 6 → ℝ}
    (hx :
      x ∈ (rational_matrix_polyhedron
        constraintMatrix constraintRhs).extremePoints ℝ)
    (k : Fin 6) :
    x k ≤ 1 := by
  have hxP :=
    (mem_rational_presentation_iff).1 (extremePoints_subset hx)
  rcases hxP with ⟨_h013, _h024, _h125, _h345, h0, h1, h2, h3, h4, h5⟩
  fin_cases k
  · by_contra hk
    have hk' : 1 < x 0 := lt_of_not_ge hk
    let ε : ℝ := (x 0 - 1) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    let r : Fin 6 → ℝ := ![(ε : ℝ), 0, 0, 0, 0, 0]
    have hminus :
        x - r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Decrease only the first coordinate; it stays above `1`, so both incident cover sums remain
      -- feasible.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h1, h3, hk']
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h2, h4, hk']
      · simp [r]
        linarith
      · simp [r]
        linarith
      · simp [r, ε, sub_eq_add_neg]
        linarith
      · simpa [r] using h1
      · simpa [r] using h2
      · simpa [r] using h3
      · simpa [r] using h4
      · simpa [r] using h5
    have hplus :
        x + r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Increasing one coordinate preserves every inequality immediately.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h1, h3]
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h2, h4]
      · simp [r]
        linarith
      · simp [r]
        linarith
      · simp [r]
        linarith
      · simpa [r] using h1
      · simpa [r] using h2
      · simpa [r] using h3
      · simpa [r] using h4
      · simpa [r] using h5
    have hr : r ≠ 0 := by
      intro hr0
      have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 0) hr0
      exact hε.ne' (by simpa [r] using hcoord)
    exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
  · by_contra hk
    have hk' : 1 < x 1 := lt_of_not_ge hk
    let ε : ℝ := (x 1 - 1) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    let r : Fin 6 → ℝ := ![(0 : ℝ), ε, 0, 0, 0, 0]
    have hminus :
        x - r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Decrease only the second coordinate; it stays above `1`, so both incident cover sums
      -- remain feasible.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h0, h3, hk']
      · simp [r]
        linarith
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h2, h5, hk']
      · simp [r]
        linarith
      · simpa [r] using h0
      · simp [r, ε, sub_eq_add_neg]
        linarith
      · simpa [r] using h2
      · simpa [r] using h3
      · simpa [r] using h4
      · simpa [r] using h5
    have hplus :
        x + r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Increasing one coordinate preserves every inequality immediately.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h0, h3]
      · simp [r]
        linarith
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h2, h5]
      · simp [r]
        linarith
      · simpa [r] using h0
      · simp [r]
        linarith
      · simpa [r] using h2
      · simpa [r] using h3
      · simpa [r] using h4
      · simpa [r] using h5
    have hr : r ≠ 0 := by
      intro hr0
      have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 1) hr0
      exact hε.ne' (by simpa [r] using hcoord)
    exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
  · by_contra hk
    have hk' : 1 < x 2 := lt_of_not_ge hk
    let ε : ℝ := (x 2 - 1) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    let r : Fin 6 → ℝ := ![(0 : ℝ), 0, ε, 0, 0, 0]
    have hminus :
        x - r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Decrease only the third coordinate; it stays above `1`, so both incident cover sums remain
      -- feasible.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r]
        linarith
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h0, h4, hk']
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h1, h5, hk']
      · simp [r]
        linarith
      · simpa [r] using h0
      · simpa [r] using h1
      · simp [r, ε, sub_eq_add_neg]
        linarith
      · simpa [r] using h3
      · simpa [r] using h4
      · simpa [r] using h5
    have hplus :
        x + r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Increasing one coordinate preserves every inequality immediately.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r]
        linarith
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h0, h4]
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h1, h5]
      · simp [r]
        linarith
      · simpa [r] using h0
      · simpa [r] using h1
      · simp [r]
        linarith
      · simpa [r] using h3
      · simpa [r] using h4
      · simpa [r] using h5
    have hr : r ≠ 0 := by
      intro hr0
      have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 2) hr0
      exact hε.ne' (by simpa [r] using hcoord)
    exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
  · by_contra hk
    have hk' : 1 < x 3 := lt_of_not_ge hk
    let ε : ℝ := (x 3 - 1) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    let r : Fin 6 → ℝ := ![(0 : ℝ), 0, 0, ε, 0, 0]
    have hminus :
        x - r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Decrease only the fourth coordinate; it stays above `1`, so both incident cover sums
      -- remain feasible.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h0, h1, hk']
      · simp [r]
        linarith
      · simp [r]
        linarith
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h4, h5, hk']
      · simpa [r] using h0
      · simpa [r] using h1
      · simpa [r] using h2
      · simp [r, ε, sub_eq_add_neg]
        linarith
      · simpa [r] using h4
      · simpa [r] using h5
    have hplus :
        x + r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Increasing one coordinate preserves every inequality immediately.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h0, h1]
      · simp [r]
        linarith
      · simp [r]
        linarith
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h4, h5]
      · simpa [r] using h0
      · simpa [r] using h1
      · simpa [r] using h2
      · simp [r]
        linarith
      · simpa [r] using h4
      · simpa [r] using h5
    have hr : r ≠ 0 := by
      intro hr0
      have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 3) hr0
      exact hε.ne' (by simpa [r] using hcoord)
    exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
  · by_contra hk
    have hk' : 1 < x 4 := lt_of_not_ge hk
    let ε : ℝ := (x 4 - 1) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    let r : Fin 6 → ℝ := ![(0 : ℝ), 0, 0, 0, ε, 0]
    have hminus :
        x - r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Decrease only the fifth coordinate; it stays above `1`, so both incident cover sums remain
      -- feasible.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r]
        linarith
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h0, h2, hk']
      · simp [r]
        linarith
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h3, h5, hk']
      · simpa [r] using h0
      · simpa [r] using h1
      · simpa [r] using h2
      · simpa [r] using h3
      · simp [r, ε, sub_eq_add_neg]
        linarith
      · simpa [r] using h5
    have hplus :
        x + r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Increasing one coordinate preserves every inequality immediately.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r]
        linarith
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h0, h2]
      · simp [r]
        linarith
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h3, h5]
      · simpa [r] using h0
      · simpa [r] using h1
      · simpa [r] using h2
      · simpa [r] using h3
      · simp [r]
        linarith
      · simpa [r] using h5
    have hr : r ≠ 0 := by
      intro hr0
      have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 4) hr0
      exact hε.ne' (by simpa [r] using hcoord)
    exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
  · by_contra hk
    have hk' : 1 < x 5 := lt_of_not_ge hk
    let ε : ℝ := (x 5 - 1) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    let r : Fin 6 → ℝ := ![(0 : ℝ), 0, 0, 0, 0, ε]
    have hminus :
        x - r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Decrease only the last coordinate; it stays above `1`, so both incident cover sums remain
      -- feasible.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r]
        linarith
      · simp [r]
        linarith
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h1, h2, hk']
      · simp [r, ε, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [h3, h4, hk']
      · simpa [r] using h0
      · simpa [r] using h1
      · simpa [r] using h2
      · simpa [r] using h3
      · simpa [r] using h4
      · simp [r, ε, sub_eq_add_neg]
        linarith
    have hplus :
        x + r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Increasing one coordinate preserves every inequality immediately.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [r]
        linarith
      · simp [r]
        linarith
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h1, h2]
      · simp [r, add_assoc, add_left_comm, add_comm]
        linarith [h3, h4]
      · simpa [r] using h0
      · simpa [r] using h1
      · simpa [r] using h2
      · simpa [r] using h3
      · simpa [r] using h4
      · simp [r]
        linarith
    have hr : r ≠ 0 := by
      intro hr0
      have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 5) hr0
      exact hε.ne' (by simpa [r] using hcoord)
    exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx

/-- If coordinates `0` and `1` vanish at an ambient extreme point, then
the remaining edge incident to that common vertex is forced to be `1`. -/
private lemma adjacentPair01_x3_eq_one
    {x : Fin 6 → ℝ}
    (hx :
      x ∈ (rational_matrix_polyhedron
        constraintMatrix constraintRhs).extremePoints ℝ)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    x 3 = 1 := by
  -- Normalize feasibility once, then row `013` and the global coordinate bound squeeze `x 3`.
  rcases
      (mem_rational_presentation_iff.1 (extremePoints_subset hx)) with
    ⟨h013, _h024, _h125, _h345, _h0, _h1, _h2, _h3, _h4, _h5⟩
  have hx3_ge : 1 ≤ x 3 := by
    linarith [h013]
  have hx3_le : x 3 ≤ 1 := coordinate_le_one_of_extremePoint hx 3
  linarith

/-- The adjacent zero pair `(0,1)` cuts out exactly the two endpoint
edge covers on that fork face. -/
private lemma adjacentPair01_cases
    {x : Fin 6 → ℝ}
    (hx :
      x ∈ (rational_matrix_polyhedron
        constraintMatrix constraintRhs).extremePoints ℝ)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    x = ![(0 : ℝ), 0, 1, 1, 0, 0] ∨
      x = ![(0 : ℝ), 0, 0, 1, 1, 1] := by
  rcases
      (mem_rational_presentation_iff.1 (extremePoints_subset hx)) with
    ⟨h013, h024, h125, h345, h0, h1, h2, h3, h4, h5⟩
  have hx3_eq : x 3 = 1 := adjacentPair01_x3_eq_one hx hx0 hx1
  have hx2_cases : x 2 = 0 ∨ x 2 = 1 := by
    by_contra hx2_not
    have hx2_ne_zero : x 2 ≠ 0 := by
      intro hx2_eq
      exact hx2_not (Or.inl hx2_eq)
    have hx2_ne_one : x 2 ≠ 1 := by
      intro hx2_eq
      exact hx2_not (Or.inr hx2_eq)
    have hx2_pos : 0 < x 2 := by
      exact lt_of_le_of_ne h2 (by simpa [eq_comm] using hx2_ne_zero)
    have hx2_lt_one : x 2 < 1 := by
      exact lt_of_le_of_ne (coordinate_le_one_of_extremePoint hx 2) hx2_ne_one
    have hx4_pos : 0 < x 4 := by
      linarith
    have hx5_pos : 0 < x 5 := by
      linarith
    let ε : ℝ := min (x 2) (min (x 4) (x 5)) / 2
    have hε_pos : 0 < ε := by
      -- Choose a positive perturbation radius smaller than the three positive free coordinates.
      dsimp [ε]
      have hmin_pos : 0 < min (x 2) (min (x 4) (x 5)) := by
        exact lt_min hx2_pos (lt_min hx4_pos hx5_pos)
      linarith
    have hε_le_x2 : ε ≤ x 2 := by
      dsimp [ε]
      have hmin_le : min (x 2) (min (x 4) (x 5)) ≤ x 2 := min_le_left _ _
      linarith
    have hε_le_x4 : ε ≤ x 4 := by
      dsimp [ε]
      have hmin_le : min (x 2) (min (x 4) (x 5)) ≤ min (x 4) (x 5) := min_le_right _ _
      have hmin_le' : min (x 4) (x 5) ≤ x 4 := min_le_left _ _
      linarith
    have hε_le_x5 : ε ≤ x 5 := by
      dsimp [ε]
      have hmin_le : min (x 2) (min (x 4) (x 5)) ≤ min (x 4) (x 5) := min_le_right _ _
      have hmin_le' : min (x 4) (x 5) ≤ x 5 := min_le_right _ _
      linarith
    let r : Fin 6 → ℝ := ![(0 : ℝ), 0, ε, 0, -ε, -ε]
    have hminus :
        x - r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- Move mass from coordinate `2` into `4` and `5`; the two active cover sums stay fixed.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h013
      · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h024
      · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h125
      · simp [r, hx3_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        linarith [hε_le_x4, hε_le_x5, h4, h5]
      · simpa [r, sub_eq_add_neg] using h0
      · simpa [r, sub_eq_add_neg] using h1
      · simp [r, sub_eq_add_neg]
        linarith
      · simpa [r, hx3_eq, sub_eq_add_neg] using h3
      · simp [r, sub_eq_add_neg]
        linarith
      · simp [r, sub_eq_add_neg]
        linarith
    have hplus :
        x + r ∈ rational_matrix_polyhedron
          constraintMatrix constraintRhs := by
      -- The opposite perturbation keeps the same two active sums fixed and preserves
      -- nonnegativity because `ε` is below `x 4` and `x 5`.
      refine (mem_rational_presentation_iff).2 ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [r, add_assoc, add_left_comm, add_comm] using h013
      · simpa [r, add_assoc, add_left_comm, add_comm] using h024
      · simpa [r, add_assoc, add_left_comm, add_comm] using h125
      · simp [r, hx3_eq, add_assoc, add_left_comm, add_comm]
        linarith [hε_le_x4, hε_le_x5, h4, h5]
      · simpa [r] using h0
      · simpa [r] using h1
      · simp [r]
        linarith
      · simpa [r, hx3_eq] using h3
      · simp [r]
        linarith
      · simp [r]
        linarith
    have hr : r ≠ 0 := by
      intro hr0
      have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 2) hr0
      exact hε_pos.ne' (by simpa [r] using hcoord)
    exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
  rcases hx2_cases with hx2_eq | hx2_eq
  · -- At the endpoint `x 2 = 0`, the remaining two cover inequalities force `x 4 = x 5 = 1`.
    have hx4_eq : x 4 = 1 := by
      have hx4_ge : 1 ≤ x 4 := by
        linarith
      have hx4_le : x 4 ≤ 1 := coordinate_le_one_of_extremePoint hx 4
      linarith
    have hx5_eq : x 5 = 1 := by
      have hx5_ge : 1 ≤ x 5 := by
        linarith
      have hx5_le : x 5 ≤ 1 := coordinate_le_one_of_extremePoint hx 5
      linarith
    right
    ext k
    fin_cases k <;> simp [hx0, hx1, hx2_eq, hx3_eq, hx4_eq, hx5_eq]
  · have hx4_zero : x 4 = 0 := by
      by_contra hx4_ne
      have hx4_pos : 0 < x 4 := by
        exact lt_of_le_of_ne h4 (by simpa [eq_comm] using hx4_ne)
      let ε : ℝ := x 4 / 2
      have hε_pos : 0 < ε := by
        dsimp [ε]
        linarith
      have hε_le_x4 : ε ≤ x 4 := by
        dsimp [ε]
        linarith
      let r : Fin 6 → ℝ := ![(0 : ℝ), 0, 0, 0, ε, 0]
      have hminus :
          x - r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        -- Once `x 2 = x 3 = 1`, coordinate `4` is pure slack and cannot stay positive at a vertex.
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h013
        · simp [r, hx2_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h125
        · simp [r, hx3_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith [h5]
        · simpa [r, sub_eq_add_neg] using h0
        · simpa [r, sub_eq_add_neg] using h1
        · simpa [r, hx2_eq, sub_eq_add_neg] using h2
        · simpa [r, hx3_eq, sub_eq_add_neg] using h3
        · simp [r, sub_eq_add_neg]
          linarith
        · simpa [r, sub_eq_add_neg] using h5
      have hplus :
          x + r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        -- Increasing the slack coordinate preserves every inequality immediately.
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [r, add_assoc, add_left_comm, add_comm] using h013
        · simp [r, hx2_eq, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, add_assoc, add_left_comm, add_comm] using h125
        · simp [r, hx3_eq, add_assoc, add_left_comm, add_comm]
          linarith [h5]
        · simpa [r] using h0
        · simpa [r] using h1
        · simpa [r, hx2_eq] using h2
        · simpa [r, hx3_eq] using h3
        · simp [r]
          linarith
        · simpa [r] using h5
      have hr : r ≠ 0 := by
        intro hr0
        have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 4) hr0
        exact hε_pos.ne' (by simpa [r] using hcoord)
      exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
    have hx5_zero : x 5 = 0 := by
      by_contra hx5_ne
      have hx5_pos : 0 < x 5 := by
        exact lt_of_le_of_ne h5 (by simpa [eq_comm] using hx5_ne)
      let ε : ℝ := x 5 / 2
      have hε_pos : 0 < ε := by
        dsimp [ε]
        linarith
      have hε_le_x5 : ε ≤ x 5 := by
        dsimp [ε]
        linarith
      let r : Fin 6 → ℝ := ![(0 : ℝ), 0, 0, 0, 0, ε]
      have hminus :
          x - r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        -- The same slack-coordinate contradiction kills coordinate `5`.
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h013
        · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h024
        · simp [r, hx2_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simp [r, hx3_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith [hx4_zero]
        · simpa [r, sub_eq_add_neg] using h0
        · simpa [r, sub_eq_add_neg] using h1
        · simpa [r, hx2_eq, sub_eq_add_neg] using h2
        · simpa [r, hx3_eq, sub_eq_add_neg] using h3
        · simpa [r, hx4_zero, sub_eq_add_neg] using h4
        · simp [r, sub_eq_add_neg]
          linarith
      have hplus :
          x + r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [r, add_assoc, add_left_comm, add_comm] using h013
        · simpa [r, add_assoc, add_left_comm, add_comm] using h024
        · simp [r, hx2_eq, add_assoc, add_left_comm, add_comm]
          linarith
        · simp [r, hx3_eq, add_assoc, add_left_comm, add_comm]
          linarith [hx4_zero]
        · simpa [r] using h0
        · simpa [r] using h1
        · simpa [r, hx2_eq] using h2
        · simpa [r, hx3_eq] using h3
        · simpa [r, hx4_zero] using h4
        · simp [r]
          linarith
      have hr : r ≠ 0 := by
        intro hr0
        have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 5) hr0
        exact hε_pos.ne' (by simpa [r] using hcoord)
      exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
    left
    ext k
    fin_cases k <;> simp [hx0, hx1, hx2_eq, hx3_eq, hx4_zero, hx5_zero]

/-- If coordinates `0` and `5` vanish, then the remaining four-cycle
cannot stay strictly positive at an ambient extreme point. -/
private lemma oppositePair05_hasThirdZero
    {x : Fin 6 → ℝ}
    (hx :
      x ∈ (rational_matrix_polyhedron
        constraintMatrix constraintRhs).extremePoints ℝ)
    (hx0 : x 0 = 0) (hx5 : x 5 = 0) :
    x 1 = 0 ∨ x 2 = 0 ∨ x 3 = 0 ∨ x 4 = 0 := by
  rcases
      (mem_rational_presentation_iff.1 (extremePoints_subset hx)) with
    ⟨h013, h024, h125, h345, h0, h1, h2, h3, h4, h5⟩
  by_contra hnone
  have hx1_ne : x 1 ≠ 0 := by
    intro hx1_eq
    exact hnone (Or.inl hx1_eq)
  have hx2_ne : x 2 ≠ 0 := by
    intro hx2_eq
    exact hnone (Or.inr (Or.inl hx2_eq))
  have hx3_ne : x 3 ≠ 0 := by
    intro hx3_eq
    exact hnone (Or.inr (Or.inr (Or.inl hx3_eq)))
  have hx4_ne : x 4 ≠ 0 := by
    intro hx4_eq
    exact hnone (Or.inr (Or.inr (Or.inr hx4_eq)))
  have hx1_pos : 0 < x 1 := by
    exact lt_of_le_of_ne h1 (by simpa [eq_comm] using hx1_ne)
  have hx2_pos : 0 < x 2 := by
    exact lt_of_le_of_ne h2 (by simpa [eq_comm] using hx2_ne)
  have hx3_pos : 0 < x 3 := by
    exact lt_of_le_of_ne h3 (by simpa [eq_comm] using hx3_ne)
  have hx4_pos : 0 < x 4 := by
    exact lt_of_le_of_ne h4 (by simpa [eq_comm] using hx4_ne)
  let ε : ℝ := min (x 1) (min (x 2) (min (x 3) (x 4))) / 2
  have hε_pos : 0 < ε := by
    -- The four-cycle perturbation radius is chosen below every positive coordinate.
    dsimp [ε]
    have hmin_pos : 0 < min (x 1) (min (x 2) (min (x 3) (x 4))) := by
      exact lt_min hx1_pos (lt_min hx2_pos (lt_min hx3_pos hx4_pos))
    linarith
  have hε_le_x1 : ε ≤ x 1 := by
    dsimp [ε]
    have hmin_le : min (x 1) (min (x 2) (min (x 3) (x 4))) ≤ x 1 := min_le_left _ _
    linarith
  have hε_le_x2 : ε ≤ x 2 := by
    dsimp [ε]
    have hmin_le : min (x 1) (min (x 2) (min (x 3) (x 4))) ≤ min (x 2) (min (x 3) (x 4)) :=
      min_le_right _ _
    have hmin_le' : min (x 2) (min (x 3) (x 4)) ≤ x 2 := min_le_left _ _
    linarith
  have hε_le_x3 : ε ≤ x 3 := by
    dsimp [ε]
    have hmin_le : min (x 1) (min (x 2) (min (x 3) (x 4))) ≤ min (x 2) (min (x 3) (x 4)) :=
      min_le_right _ _
    have hmin_le' : min (x 2) (min (x 3) (x 4)) ≤ min (x 3) (x 4) := min_le_right _ _
    have hmin_le'' : min (x 3) (x 4) ≤ x 3 := min_le_left _ _
    linarith
  have hε_le_x4 : ε ≤ x 4 := by
    dsimp [ε]
    have hmin_le : min (x 1) (min (x 2) (min (x 3) (x 4))) ≤ min (x 2) (min (x 3) (x 4)) :=
      min_le_right _ _
    have hmin_le' : min (x 2) (min (x 3) (x 4)) ≤ min (x 3) (x 4) := min_le_right _ _
    have hmin_le'' : min (x 3) (x 4) ≤ x 4 := min_le_right _ _
    linarith
  let r : Fin 6 → ℝ := ![(0 : ℝ), ε, -ε, -ε, ε, 0]
  have hminus :
      x - r ∈ rational_matrix_polyhedron
        constraintMatrix constraintRhs := by
    -- The cycle direction preserves all four covering sums exactly.
    refine (mem_rational_presentation_iff).2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h013
    · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h024
    · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h125
    · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h345
    · simpa [r, sub_eq_add_neg] using h0
    · simp [r, sub_eq_add_neg]
      linarith
    · simp [r, sub_eq_add_neg]
      linarith
    · simp [r, sub_eq_add_neg]
      linarith
    · simp [r, sub_eq_add_neg]
      linarith
    · simpa [r, sub_eq_add_neg] using h5
  have hplus :
      x + r ∈ rational_matrix_polyhedron
        constraintMatrix constraintRhs := by
    refine (mem_rational_presentation_iff).2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [r, add_assoc, add_left_comm, add_comm] using h013
    · simpa [r, add_assoc, add_left_comm, add_comm] using h024
    · simpa [r, add_assoc, add_left_comm, add_comm] using h125
    · simpa [r, add_assoc, add_left_comm, add_comm] using h345
    · simpa [r] using h0
    · simp [r]
      linarith
    · simp [r]
      linarith
    · simp [r]
      linarith
    · simp [r]
      linarith
    · simpa [r] using h5
  have hr : r ≠ 0 := by
    intro hr0
    have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 1) hr0
    exact hε_pos.ne' (by simpa [r] using hcoord)
  exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx

/-- The opposite zero pair `(0,5)` leaves only the two perfect-matching
edge covers. -/
private lemma oppositePair05_cases
    {x : Fin 6 → ℝ}
    (hx :
      x ∈ (rational_matrix_polyhedron
        constraintMatrix constraintRhs).extremePoints ℝ)
    (hx0 : x 0 = 0) (hx5 : x 5 = 0) :
    x = ![(0 : ℝ), 1, 0, 0, 1, 0] ∨
      x = ![(0 : ℝ), 0, 1, 1, 0, 0] := by
  rcases
      (mem_rational_presentation_iff.1 (extremePoints_subset hx)) with
    ⟨h013, h024, h125, h345, h0, h1, h2, h3, h4, h5⟩
  rcases oppositePair05_hasThirdZero hx hx0 hx5 with
    hx1_eq | hx2_eq | hx3_eq | hx4_eq
  · -- If `x 1 = 0`, then `x 2 = x 3 = 1` and the remaining slack coordinate must vanish.
    have hx3_one : x 3 = 1 := by
      have hx3_ge : 1 ≤ x 3 := by
        linarith
      have hx3_le : x 3 ≤ 1 := coordinate_le_one_of_extremePoint hx 3
      linarith
    have hx2_one : x 2 = 1 := by
      have hx2_ge : 1 ≤ x 2 := by
        linarith
      have hx2_le : x 2 ≤ 1 := coordinate_le_one_of_extremePoint hx 2
      linarith
    have hx4_zero : x 4 = 0 := by
      by_contra hx4_ne
      have hx4_pos : 0 < x 4 := by
        exact lt_of_le_of_ne h4 (by simpa [eq_comm] using hx4_ne)
      let ε : ℝ := x 4 / 2
      have hε_pos : 0 < ε := by
        dsimp [ε]
        linarith
      have hε_le_x4 : ε ≤ x 4 := by
        dsimp [ε]
        linarith
      let r : Fin 6 → ℝ := ![(0 : ℝ), 0, 0, 0, ε, 0]
      have hminus :
          x - r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [r, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h013
        · simp [r, hx2_one, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx1_eq, hx5, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h125
        · simp [r, hx3_one, hx5, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, sub_eq_add_neg] using h0
        · simpa [r, hx1_eq, sub_eq_add_neg] using h1
        · simpa [r, hx2_one, sub_eq_add_neg] using h2
        · simpa [r, hx3_one, sub_eq_add_neg] using h3
        · simp [r, sub_eq_add_neg]
          linarith
        · simpa [r, hx5, sub_eq_add_neg] using h5
      have hplus :
          x + r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [r, add_assoc, add_left_comm, add_comm] using h013
        · simp [r, hx2_one, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx1_eq, hx5, add_assoc, add_left_comm, add_comm] using h125
        · simp [r, hx3_one, hx5, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r] using h0
        · simpa [r, hx1_eq] using h1
        · simpa [r, hx2_one] using h2
        · simpa [r, hx3_one] using h3
        · simp [r]
          linarith
        · simpa [r, hx5] using h5
      have hr : r ≠ 0 := by
        intro hr0
        have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 4) hr0
        exact hε_pos.ne' (by simpa [r] using hcoord)
      exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
    right
    ext k
    fin_cases k <;> simp [hx0, hx1_eq, hx2_one, hx3_one, hx4_zero, hx5]
  · have hx4_one : x 4 = 1 := by
      have hx4_ge : 1 ≤ x 4 := by
        linarith
      have hx4_le : x 4 ≤ 1 := coordinate_le_one_of_extremePoint hx 4
      linarith
    have hx1_one : x 1 = 1 := by
      have hx1_ge : 1 ≤ x 1 := by
        linarith
      have hx1_le : x 1 ≤ 1 := coordinate_le_one_of_extremePoint hx 1
      linarith
    have hx3_zero : x 3 = 0 := by
      by_contra hx3_ne
      have hx3_pos : 0 < x 3 := by
        exact lt_of_le_of_ne h3 (by simpa [eq_comm] using hx3_ne)
      let ε : ℝ := x 3 / 2
      have hε_pos : 0 < ε := by
        dsimp [ε]
        linarith
      have hε_le_x3 : ε ≤ x 3 := by
        dsimp [ε]
        linarith
      let r : Fin 6 → ℝ := ![(0 : ℝ), 0, 0, ε, 0, 0]
      have hminus :
          x - r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [r, hx1_one, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx2_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h024
        · simpa [r, hx5, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h125
        · simp [r, hx4_one, hx5, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, sub_eq_add_neg] using h0
        · simpa [r, hx1_one, sub_eq_add_neg] using h1
        · simpa [r, hx2_eq, sub_eq_add_neg] using h2
        · simp [r, sub_eq_add_neg]
          linarith
        · simpa [r, hx4_one, sub_eq_add_neg] using h4
        · simpa [r, hx5, sub_eq_add_neg] using h5
      have hplus :
          x + r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [r, hx1_one, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx2_eq, add_assoc, add_left_comm, add_comm] using h024
        · simpa [r, hx5, add_assoc, add_left_comm, add_comm] using h125
        · simp [r, hx4_one, hx5, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r] using h0
        · simpa [r, hx1_one] using h1
        · simpa [r, hx2_eq] using h2
        · simp [r]
          linarith
        · simpa [r, hx4_one] using h4
        · simpa [r, hx5] using h5
      have hr : r ≠ 0 := by
        intro hr0
        have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 3) hr0
        exact hε_pos.ne' (by simpa [r] using hcoord)
      exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
    left
    ext k
    fin_cases k <;> simp [hx0, hx1_one, hx2_eq, hx3_zero, hx4_one, hx5]
  · have hx1_one : x 1 = 1 := by
      have hx1_ge : 1 ≤ x 1 := by
        linarith
      have hx1_le : x 1 ≤ 1 := coordinate_le_one_of_extremePoint hx 1
      linarith
    have hx4_one : x 4 = 1 := by
      have hx4_ge : 1 ≤ x 4 := by
        linarith
      have hx4_le : x 4 ≤ 1 := coordinate_le_one_of_extremePoint hx 4
      linarith
    have hx2_zero : x 2 = 0 := by
      by_contra hx2_ne
      have hx2_pos : 0 < x 2 := by
        exact lt_of_le_of_ne h2 (by simpa [eq_comm] using hx2_ne)
      let ε : ℝ := x 2 / 2
      have hε_pos : 0 < ε := by
        dsimp [ε]
        linarith
      have hε_le_x2 : ε ≤ x 2 := by
        dsimp [ε]
        linarith
      let r : Fin 6 → ℝ := ![(0 : ℝ), 0, ε, 0, 0, 0]
      have hminus :
          x - r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [r, hx1_one, hx3_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h013
        · simp [r, hx4_one, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simp [r, hx1_one, hx5, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx3_eq, hx4_one, hx5, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
            using h345
        · simpa [r, sub_eq_add_neg] using h0
        · simpa [r, hx1_one, sub_eq_add_neg] using h1
        · simp [r, sub_eq_add_neg]
          linarith
        · simpa [r, hx3_eq, sub_eq_add_neg] using h3
        · simpa [r, hx4_one, sub_eq_add_neg] using h4
        · simpa [r, hx5, sub_eq_add_neg] using h5
      have hplus :
          x + r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [r, hx1_one, hx3_eq, add_assoc, add_left_comm, add_comm] using h013
        · simp [r, hx4_one, add_assoc, add_left_comm, add_comm]
          linarith
        · simp [r, hx1_one, hx5, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx3_eq, hx4_one, hx5, add_assoc, add_left_comm, add_comm] using h345
        · simpa [r] using h0
        · simpa [r, hx1_one] using h1
        · simp [r]
          linarith
        · simpa [r, hx3_eq] using h3
        · simpa [r, hx4_one] using h4
        · simpa [r, hx5] using h5
      have hr : r ≠ 0 := by
        intro hr0
        have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 2) hr0
        exact hε_pos.ne' (by simpa [r] using hcoord)
      exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
    left
    ext k
    fin_cases k <;> simp [hx0, hx1_one, hx2_zero, hx3_eq, hx4_one, hx5]
  · have hx2_one : x 2 = 1 := by
      have hx2_ge : 1 ≤ x 2 := by
        linarith
      have hx2_le : x 2 ≤ 1 := coordinate_le_one_of_extremePoint hx 2
      linarith
    have hx3_one : x 3 = 1 := by
      have hx3_ge : 1 ≤ x 3 := by
        linarith
      have hx3_le : x 3 ≤ 1 := coordinate_le_one_of_extremePoint hx 3
      linarith
    have hx1_zero : x 1 = 0 := by
      by_contra hx1_ne
      have hx1_pos : 0 < x 1 := by
        exact lt_of_le_of_ne h1 (by simpa [eq_comm] using hx1_ne)
      let ε : ℝ := x 1 / 2
      have hε_pos : 0 < ε := by
        dsimp [ε]
        linarith
      have hε_le_x1 : ε ≤ x 1 := by
        dsimp [ε]
        linarith
      let r : Fin 6 → ℝ := ![(0 : ℝ), ε, 0, 0, 0, 0]
      have hminus :
          x - r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [r, hx3_one, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx2_one, hx4_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h024
        · simp [r, hx2_one, hx5, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx3_one, hx4_eq, hx5, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
            using h345
        · simpa [r, sub_eq_add_neg] using h0
        · simp [r, sub_eq_add_neg]
          linarith
        · simpa [r, hx2_one, sub_eq_add_neg] using h2
        · simpa [r, hx3_one, sub_eq_add_neg] using h3
        · simpa [r, hx4_eq, sub_eq_add_neg] using h4
        · simpa [r, hx5, sub_eq_add_neg] using h5
      have hplus :
          x + r ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        refine (mem_rational_presentation_iff).2 ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [r, hx3_one, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx2_one, hx4_eq, add_assoc, add_left_comm, add_comm] using h024
        · simp [r, hx2_one, hx5, add_assoc, add_left_comm, add_comm]
          linarith
        · simpa [r, hx3_one, hx4_eq, hx5, add_assoc, add_left_comm, add_comm] using h345
        · simpa [r] using h0
        · simp [r]
          linarith
        · simpa [r, hx2_one] using h2
        · simpa [r, hx3_one] using h3
        · simpa [r, hx4_eq] using h4
        · simpa [r, hx5] using h5
      have hr : r ≠ 0 := by
        intro hr0
        have hcoord := congrArg (fun v : Fin 6 → ℝ ↦ v 1) hr0
        exact hε_pos.ne' (by simpa [r] using hcoord)
      exact (notExtreme_of_twoSidedPerturbation hminus hplus hr) hx
    right
    ext k
    fin_cases k <;> simp [hx0, hx1_zero, hx2_one, hx3_one, hx4_eq, hx5]


/-- Relabel the six edge coordinates by a permutation of `Fin 6`. -/
private abbrev relabel (σ : Equiv.Perm (Fin 6)) :
    (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ σ

/-- Evaluating the relabeled vector amounts to precomposing by the
chosen permutation. -/
@[simp] private lemma relabel_apply
    (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → ℝ) (k : Fin 6) :
    relabel σ x k = x (σ k) := by
  rfl

/-- The set of seven explicit `0,1` edge covers of `K₄`. -/
private def explicitCoverSet : Set (Fin 6 → ℝ) :=
  {x |
    x = ![(1 : ℝ), 0, 0, 0, 0, 1] ∨
      x = ![(0 : ℝ), 1, 0, 0, 1, 0] ∨
      x = ![(0 : ℝ), 0, 1, 1, 0, 0] ∨
      x = ![(1 : ℝ), 1, 0, 1, 0, 0] ∨
      x = ![(1 : ℝ), 0, 1, 0, 1, 0] ∨
      x = ![(0 : ℝ), 1, 1, 0, 0, 1] ∨
      x = ![(0 : ℝ), 0, 0, 1, 1, 1]}

/-- Membership in `explicitCoverSet` is the disjunction of equality with one
of its seven edge-cover vectors. -/
private lemma mem_explicitCoverSet_iff
    {x : Fin 6 → ℝ} :
    x ∈ explicitCoverSet ↔
      x = ![(1 : ℝ), 0, 0, 0, 0, 1] ∨
        x = ![(0 : ℝ), 1, 0, 0, 1, 0] ∨
        x = ![(0 : ℝ), 0, 1, 1, 0, 0] ∨
        x = ![(1 : ℝ), 1, 0, 1, 0, 0] ∨
        x = ![(1 : ℝ), 0, 1, 0, 1, 0] ∨
        x = ![(0 : ℝ), 1, 1, 0, 0, 1] ∨
        x = ![(0 : ℝ), 0, 0, 1, 1, 1] :=
  Iff.rfl

/-- The coordinate map `[0,2,1,4,3,5]` is injective. -/
private lemma permA_injective :
    Function.Injective (fun i : Fin 6 ↦ ![(0 : Fin 6), 2, 1, 4, 3, 5] i) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simpa using hij

/-- Swapping vertices `0` and `1` acts on edge coordinates by `(1 2)(3 4)`. -/
private noncomputable def permA : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective
    (fun i : Fin 6 ↦ ![(0 : Fin 6), 2, 1, 4, 3, 5] i)
    (Finite.injective_iff_bijective.1 permA_injective)

/-- The coordinate map `[1,0,2,3,5,4]` is injective. -/
private lemma permB_injective :
    Function.Injective (fun i : Fin 6 ↦ ![(1 : Fin 6), 0, 2, 3, 5, 4] i) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simpa using hij

/-- Swapping vertices `1` and `2` acts on edge coordinates by `(0 1)(4 5)`. -/
private noncomputable def permB : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective
    (fun i : Fin 6 ↦ ![(1 : Fin 6), 0, 2, 3, 5, 4] i)
    (Finite.injective_iff_bijective.1 permB_injective)

/-- The coordinate map `[0,3,4,1,2,5]` is injective. -/
private lemma permC_injective :
    Function.Injective (fun i : Fin 6 ↦ ![(0 : Fin 6), 3, 4, 1, 2, 5] i) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simpa using hij

/-- Swapping vertices `2` and `3` acts on edge coordinates by `(1 3)(2 4)`. -/
private noncomputable def permC : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective
    (fun i : Fin 6 ↦ ![(0 : Fin 6), 3, 4, 1, 2, 5] i)
    (Finite.injective_iff_bijective.1 permC_injective)

/-- A relabeling preserves covers when it maps both the rational covering
polyhedron and the set of explicit `0,1` covers onto themselves. -/
private def preservesCovers (σ : Equiv.Perm (Fin 6)) : Prop :=
  relabel σ ''
      rational_matrix_polyhedron
        constraintMatrix constraintRhs =
    rational_matrix_polyhedron
      constraintMatrix constraintRhs ∧
  relabel σ '' explicitCoverSet =
    explicitCoverSet

/-- The identity relabeling preserves the covering polyhedron and the explicit
cover set. -/
private lemma preservesCovers_refl :
    preservesCovers (Equiv.refl (Fin 6)) := by
  change id '' rational_matrix_polyhedron constraintMatrix constraintRhs =
      rational_matrix_polyhedron constraintMatrix constraintRhs ∧
    id '' explicitCoverSet = explicitCoverSet
  simp

/-- The generator `(1 2)(3 4)` preserves the covering polyhedron and
the explicit-cover set. -/
private lemma preservesCovers_permA :
    preservesCovers permA := by
  have hpoly :
      ∀ {x : Fin 6 → ℝ},
        x ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs →
          relabel permA x ∈
            rational_matrix_polyhedron
              constraintMatrix constraintRhs := by
    intro x hx
    -- The generator only swaps the first two covering rows and the coordinates `(1,2)`, `(3,4)`.
    rcases (mem_rational_presentation_iff).1 hx with
      ⟨h013, h024, h125, h345, h0, h1, h2, h3, h4, h5⟩
    refine (mem_rational_presentation_iff).2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [permA, add_assoc, add_left_comm, add_comm] using h024
    · simpa [permA, add_assoc, add_left_comm, add_comm] using h013
    · simpa [permA, add_assoc, add_left_comm, add_comm] using h125
    · simpa [permA, add_assoc, add_left_comm, add_comm] using h345
    · simpa [permA] using h0
    · simpa [permA] using h2
    · simpa [permA] using h1
    · simpa [permA] using h4
    · simpa [permA] using h3
    · simpa [permA] using h5
  have hcover :
      ∀ {x : Fin 6 → ℝ}, x ∈ explicitCoverSet →
        relabel permA x ∈ explicitCoverSet := by
    intro x hx
    -- Each explicit cover is sent to another explicit cover in the same seven-element list.
    rw [mem_explicitCoverSet_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by ext k <;> fin_cases k <;> rfl)
    · exact Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl)))
    · exact Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext k <;> fin_cases k <;> rfl))))))
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hpoly hx
    · intro hy
      refine ⟨relabel permA y, hpoly hy, ?_⟩
      -- Applying the involution twice restores the original coordinate vector.
      ext k
      fin_cases k <;> simp [relabel, permA]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hcover hx
    · intro hy
      refine ⟨relabel permA y, hcover hy, ?_⟩
      -- The same involution argument brings the explicit vector back unchanged.
      ext k
      fin_cases k <;> simp [relabel, permA]

/-- The generator `(0 1)(4 5)` preserves the covering polyhedron and
the explicit-cover set. -/
private lemma preservesCovers_permB :
    preservesCovers permB := by
  have hpoly :
      ∀ {x : Fin 6 → ℝ},
        x ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs →
          relabel permB x ∈
            rational_matrix_polyhedron
              constraintMatrix constraintRhs := by
    intro x hx
    -- This generator swaps the two edges at one endpoint and the opposite two edges.
    rcases (mem_rational_presentation_iff).1 hx with
      ⟨h013, h024, h125, h345, h0, h1, h2, h3, h4, h5⟩
    refine (mem_rational_presentation_iff).2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [permB, add_assoc, add_left_comm, add_comm] using h013
    · simpa [permB, add_assoc, add_left_comm, add_comm] using h125
    · simpa [permB, add_assoc, add_left_comm, add_comm] using h024
    · simpa [permB, add_assoc, add_left_comm, add_comm] using h345
    · simpa [permB] using h1
    · simpa [permB] using h0
    · simpa [permB] using h2
    · simpa [permB] using h3
    · simpa [permB] using h5
    · simpa [permB] using h4
  have hcover :
      ∀ {x : Fin 6 → ℝ}, x ∈ explicitCoverSet →
        relabel permB x ∈ explicitCoverSet := by
    intro x hx
    -- The seven explicit covers are stable under this edge relabeling as well.
    rw [mem_explicitCoverSet_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl))
    · exact Or.inl (by ext k <;> fin_cases k <;> rfl)
    · exact Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext k <;> fin_cases k <;> rfl))))))
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hpoly hx
    · intro hy
      refine ⟨relabel permB y, hpoly hy, ?_⟩
      -- The generator is an involution on coordinates.
      ext k
      fin_cases k <;> simp [relabel, permB]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hcover hx
    · intro hy
      refine ⟨relabel permB y, hcover hy, ?_⟩
      -- The same involution transports explicit covers back to their original coordinates.
      ext k
      fin_cases k <;> simp [relabel, permB]

/-- The generator `(1 3)(2 4)` preserves the covering polyhedron and
the explicit-cover set. -/
private lemma preservesCovers_permC :
    preservesCovers permC := by
  have hpoly :
      ∀ {x : Fin 6 → ℝ},
        x ∈ rational_matrix_polyhedron
            constraintMatrix constraintRhs →
          relabel permC x ∈
            rational_matrix_polyhedron
              constraintMatrix constraintRhs := by
    intro x hx
    -- This generator fixes the first two cover rows and swaps the last two.
    rcases (mem_rational_presentation_iff).1 hx with
      ⟨h013, h024, h125, h345, h0, h1, h2, h3, h4, h5⟩
    refine (mem_rational_presentation_iff).2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [permC, add_assoc, add_left_comm, add_comm] using h013
    · simpa [permC, add_assoc, add_left_comm, add_comm] using h024
    · simpa [permC, add_assoc, add_left_comm, add_comm] using h345
    · simpa [permC, add_assoc, add_left_comm, add_comm] using h125
    · simpa [permC] using h0
    · simpa [permC] using h3
    · simpa [permC] using h4
    · simpa [permC] using h1
    · simpa [permC] using h2
    · simpa [permC] using h5
  have hcover :
      ∀ {x : Fin 6 → ℝ}, x ∈ explicitCoverSet →
        relabel permC x ∈ explicitCoverSet := by
    intro x hx
    -- The explicit list is again closed because the generator comes from a vertex swap of `K₄`.
    rw [mem_explicitCoverSet_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by ext k <;> fin_cases k <;> rfl)
    · exact Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl)))
    · exact Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext k <;> fin_cases k <;> rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext k <;> fin_cases k <;> rfl))))))
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hpoly hx
    · intro hy
      refine ⟨relabel permC y, hpoly hy, ?_⟩
      -- The coordinate relabeling is involutive.
      ext k
      fin_cases k <;> simp [relabel, permC]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hcover hx
    · intro hy
      refine ⟨relabel permC y, hcover hy, ?_⟩
      -- Explicit covers return unchanged after relabeling twice.
      ext k
      fin_cases k <;> simp [relabel, permC]

/-- Relabeling by a product of two permutations is the same as relabeling
by the second permutation and then by the first. -/
private lemma relabel_trans_image
    (σ τ : Equiv.Perm (Fin 6)) (S : Set (Fin 6 → ℝ)) :
    relabel (σ.trans τ) '' S =
      relabel σ '' (relabel τ '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    -- Expand the composed relabeling once so the image witness is explicit.
    refine ⟨relabel τ x, ⟨x, hx, rfl⟩, ?_⟩
    ext k
    simp [relabel, Equiv.trans_apply]
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    -- Collapse the nested image witness back to the single composed relabeling.
    refine ⟨x, hx, ?_⟩
    ext k
    simp [relabel, Equiv.trans_apply]

/-- Relabelings preserving both the covering polyhedron and the explicit cover
set are closed under composition. -/
private lemma preservesCovers_trans
    {σ τ : Equiv.Perm (Fin 6)}
    (hσ : preservesCovers σ)
    (hτ : preservesCovers τ) :
    preservesCovers (σ.trans τ) := by
  constructor
  · -- Compose the two image equalities through the relabeling identity above.
    calc
      relabel (σ.trans τ) ''
          rational_matrix_polyhedron
            constraintMatrix constraintRhs =
        relabel σ ''
          (relabel τ ''
            rational_matrix_polyhedron
              constraintMatrix constraintRhs) := by
        simpa using
          relabel_trans_image σ τ
            (rational_matrix_polyhedron
              constraintMatrix constraintRhs)
      _ =
        relabel σ ''
          rational_matrix_polyhedron
            constraintMatrix constraintRhs := by
        rw [hτ.1]
      _ =
        rational_matrix_polyhedron
          constraintMatrix constraintRhs := hσ.1
  · -- The same image calculation transports the explicit cover set.
    calc
      relabel (σ.trans τ) '' explicitCoverSet =
        relabel σ '' (relabel τ '' explicitCoverSet) := by
        simpa using relabel_trans_image σ τ explicitCoverSet
      _ = relabel σ '' explicitCoverSet := by
        rw [hτ.2]
      _ = explicitCoverSet := hσ.2

/-- Every ordered pair of distinct coordinates can be relabeled to one of
the representative zero pairs `(0,1)` or `(0,5)`. -/
private lemma zeroPairRepresentativePermutation
    {i j : Fin 6} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 6), preservesCovers σ ∧
      ((σ 0 = i ∧ σ 1 = j) ∨ (σ 0 = i ∧ σ 5 = j)) := by
  -- The only remaining combinatorics is the finite table of ordered edge pairs of `K₄`.
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · refine ⟨(Equiv.refl (Fin 6)), preservesCovers_refl, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨permA, preservesCovers_permA, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨permC, preservesCovers_permC, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(permA).trans permC,
      preservesCovers_trans preservesCovers_permA
        preservesCovers_permC, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨permA, preservesCovers_permA, ?_⟩
    right
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨permB, preservesCovers_permB, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · exact (hij rfl).elim
  · refine ⟨(permA).trans permB,
      preservesCovers_trans preservesCovers_permA
        preservesCovers_permB, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(permC).trans permB,
      preservesCovers_trans preservesCovers_permC
        preservesCovers_permB, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨permB, preservesCovers_permB, ?_⟩
    right
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨((permA).trans permC).trans permB,
      preservesCovers_trans
        (preservesCovers_trans preservesCovers_permA
          preservesCovers_permC)
        preservesCovers_permB, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(permB).trans permA,
      preservesCovers_trans preservesCovers_permB
        preservesCovers_permA, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨((permA).trans permB).trans permA,
      preservesCovers_trans
        (preservesCovers_trans preservesCovers_permA
          preservesCovers_permB)
        preservesCovers_permA, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · exact (hij rfl).elim
  · refine ⟨(permB).trans permA,
      preservesCovers_trans preservesCovers_permB
        preservesCovers_permA, ?_⟩
    right
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨((permC).trans permB).trans permA,
      preservesCovers_trans
        (preservesCovers_trans preservesCovers_permC
          preservesCovers_permB)
        preservesCovers_permA, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(((permA).trans permC).trans
        permB).trans permA,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans preservesCovers_permA
            preservesCovers_permC)
          preservesCovers_permB)
        preservesCovers_permA, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(permB).trans permC,
      preservesCovers_trans preservesCovers_permB
        preservesCovers_permC, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨((permB).trans permC).trans permB,
      preservesCovers_trans
        (preservesCovers_trans preservesCovers_permB
          preservesCovers_permC)
        preservesCovers_permB, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(permB).trans permC,
      preservesCovers_trans preservesCovers_permB
        preservesCovers_permC, ?_⟩
    right
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · exact (hij rfl).elim
  · refine ⟨((permA).trans permB).trans permC,
      preservesCovers_trans
        (preservesCovers_trans preservesCovers_permA
          preservesCovers_permB)
        preservesCovers_permC, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(((permA).trans permB).trans
        permC).trans permB,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans preservesCovers_permA
            preservesCovers_permB)
          preservesCovers_permC)
        preservesCovers_permB, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨((permB).trans permA).trans permC,
      preservesCovers_trans
        (preservesCovers_trans preservesCovers_permB
          preservesCovers_permA)
        preservesCovers_permC, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨((permB).trans permA).trans permC,
      preservesCovers_trans
        (preservesCovers_trans preservesCovers_permB
          preservesCovers_permA)
        preservesCovers_permC, ?_⟩
    right
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(((permB).trans permC).trans
        permB).trans permA,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans preservesCovers_permB
            preservesCovers_permC)
          preservesCovers_permB)
        preservesCovers_permA, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(((permA).trans permB).trans
        permA).trans permC,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans preservesCovers_permA
            preservesCovers_permB)
          preservesCovers_permA)
        preservesCovers_permC, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · exact (hij rfl).elim
  · refine ⟨((((permA).trans permB).trans
        permC).trans permB).trans permA,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans
            (preservesCovers_trans preservesCovers_permA
              preservesCovers_permB)
            preservesCovers_permC)
          preservesCovers_permB)
        preservesCovers_permA, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(((permB).trans permA).trans
        permC).trans permB,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans preservesCovers_permB
            preservesCovers_permA)
          preservesCovers_permC)
        preservesCovers_permB, ?_⟩
    right
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(((permB).trans permA).trans
        permC).trans permB,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans preservesCovers_permB
            preservesCovers_permA)
          preservesCovers_permC)
        preservesCovers_permB, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨((((permB).trans permA).trans
        permC).trans permB).trans permA,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans
            (preservesCovers_trans preservesCovers_permB
              preservesCovers_permA)
            preservesCovers_permC)
          preservesCovers_permB)
        preservesCovers_permA, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨((((permA).trans permB).trans
        permA).trans permC).trans permB,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans
            (preservesCovers_trans preservesCovers_permA
              preservesCovers_permB)
            preservesCovers_permA)
          preservesCovers_permC)
        preservesCovers_permB, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · refine ⟨(((((permA).trans permB).trans
        permA).trans permC).trans
        permB).trans permA,
      preservesCovers_trans
        (preservesCovers_trans
          (preservesCovers_trans
            (preservesCovers_trans
              (preservesCovers_trans preservesCovers_permA
                preservesCovers_permB)
              preservesCovers_permA)
            preservesCovers_permC)
          preservesCovers_permB)
        preservesCovers_permA, ?_⟩
    left
    constructor
    · simp [Equiv.trans_apply, permA, permB, permC]
    · simp [Equiv.trans_apply, permA, permB, permC]
  · exact (hij rfl).elim

/-- Once two zero coordinates are fixed, the ambient extreme point must
be one of the seven explicit `0,1` edge covers. -/
private lemma explicitCoverVector_of_twoZeroCoordinates
    {x : Fin 6 → ℝ}
    (hx :
      x ∈ (rational_matrix_polyhedron
        constraintMatrix constraintRhs).extremePoints ℝ)
    {i j : Fin 6} (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) :
    x = ![(1 : ℝ), 0, 0, 0, 0, 1] ∨
      x = ![(0 : ℝ), 1, 0, 0, 1, 0] ∨
      x = ![(0 : ℝ), 0, 1, 1, 0, 0] ∨
      x = ![(1 : ℝ), 1, 0, 1, 0, 0] ∨
      x = ![(1 : ℝ), 0, 1, 0, 1, 0] ∨
      x = ![(0 : ℝ), 1, 1, 0, 0, 1] ∨
      x = ![(0 : ℝ), 0, 0, 1, 1, 1] := by
  -- Relabel the zero coordinates to the adjacent or opposite representative pair.
  obtain ⟨σ, hσ, hrep⟩ := zeroPairRepresentativePermutation hij
  let y : Fin 6 → ℝ := relabel σ x
  have hyImage :
      y ∈ relabel σ ''
        (rational_matrix_polyhedron
          constraintMatrix
          constraintRhs).extremePoints ℝ := by
    exact ⟨x, hx, rfl⟩
  have hyExtreme :
      y ∈ (rational_matrix_polyhedron
        constraintMatrix constraintRhs).extremePoints ℝ := by
    -- Transport the vertex fact along the good relabeling.
    rw [image_extremePoints, hσ.1] at hyImage
    exact hyImage
  have hyExplicit : y ∈ explicitCoverSet := by
    rw [mem_explicitCoverSet_iff]
    rcases hrep with ⟨hσ0, hσ1⟩ | ⟨hσ0, hσ5⟩
    · -- The adjacent representative `(0,1)` is already classified.
      have hy0 : y 0 = 0 := by
        simpa [y, relabel, hσ0] using hi
      have hy1 : y 1 = 0 := by
        simpa [y, relabel, hσ1] using hj
      rcases adjacentPair01_cases hyExtreme hy0 hy1 with hy3 | hy7
      · exact Or.inr (Or.inr (Or.inl hy3))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hy7)))))
    · -- The opposite representative `(0,5)` is handled by the second branch lemma.
      have hy0 : y 0 = 0 := by
        simpa [y, relabel, hσ0] using hi
      have hy5 : y 5 = 0 := by
        simpa [y, relabel, hσ5] using hj
      rcases oppositePair05_cases hyExtreme hy0 hy5 with hy2 | hy3
      · exact Or.inr (Or.inl hy2)
      · exact Or.inr (Or.inr (Or.inl hy3))
  have hyImageCover :
      y ∈ relabel σ '' explicitCoverSet := by
    -- Rewrite the explicit-cover membership through the preserved image.
    rw [hσ.2]
    exact hyExplicit
  rcases hyImageCover with ⟨z, hz, hzEq⟩
  have hzx : z = x := by
    -- Injectivity of the relabeling map transports the representative cover back to `x`.
    apply (relabel σ).injective
    simpa [y] using hzEq
  rw [hzx] at hz
  exact (mem_explicitCoverSet_iff).1 hz

/-- Each vertex of the rational edge-cover presentation is an integer vector,
since it is one of the seven explicit `0,1` covers of `K₄`. -/
private lemma rationalVertex_mem_integerVectors
    {x : Fin 6 → ℝ}
    (hx :
      x ∈ (rational_matrix_polyhedron
        constraintMatrix constraintRhs).extremePoints ℝ) :
    x ∈ integerVectors 6 := by
  -- Two vanishing coordinates suffice to classify the vertex.
  obtain ⟨i, j, hij, hix, hjx⟩ :=
    extremePoint_has_two_zero_coordinates hx
  exact explicitCoverVector_mem_integerVectors
    (explicitCoverVector_of_twoZeroCoordinates hx hij hix hjx)

/-- The nonnegative edge-cover polyhedron of `K₄` is integral. -/
theorem polyhedron_integral :
    ReasLib.Optimization.IntegerProgramming.is_integral polyhedron := by
  -- Find an integral vertex on the exposed face of maximizers.
  rw [polyhedron_eq_rational_matrix_polyhedron]
  refine
    (rational_polyhedron_is_integral_iff_maxima_attained_by_integral_points
      (P := rational_matrix_polyhedron
        constraintMatrix constraintRhs)
      (hP := by
        refine ⟨4 + 6, constraintMatrix, constraintRhs, ?_⟩
        rfl)).2 ?_
  intro c z hGreatest
  rcases hGreatest.1 with ⟨x0, hx0P, hx0_obj⟩
  let P :=
    rational_matrix_polyhedron
      constraintMatrix constraintRhs
  let F := face_set P c z
  have hP_eq :
      P = nonnegative_matrix_polyhedron (-incidenceMatrix) (-coverRhs) := by
    calc
      P = polyhedron := by
        simpa [P] using polyhedron_eq_rational_matrix_polyhedron.symm
      _ = nonnegative_matrix_polyhedron (-incidenceMatrix) (-coverRhs) :=
        polyhedron_eq_nonnegative_matrix_polyhedron
  have hF_polyhedron : is_polyhedron F := by
    simpa [F, hP_eq] using
      face_set_nonnegative_matrix_polyhedron_is_polyhedron
        (-incidenceMatrix) (-coverRhs) c z
  have hvalid : is_valid_inequality P c z := by
    apply is_valid_inequality_iff.mpr
    intro y hyP
    exact hGreatest.2 ⟨y, hyP, rfl⟩
  have hx0F : x0 ∈ F := by
    rw [mem_face_set_iff]
    exact ⟨hx0P, hx0_obj⟩
  have hF_nonempty : F.Nonempty := ⟨x0, hx0F⟩
  have hF_exposed : IsExposed ℝ P F := by
    simpa [F] using isExposed_face_set_of_valid_inequality hvalid
  have hF_lineality : _root_.linealitySpace ℝ F = ({0} : Set (Fin 6 → ℝ)) := by
    ext r
    constructor
    · intro hr
      have hr_zero :
          r = 0 := by
        exact
          eq_zero_of_mem_linealitySpace_of_subset
            (F := F)
            (hF_subset := by
              intro y hy
              simpa [P, polyhedron_eq_rational_matrix_polyhedron] using
                (mem_face_set_iff.mp hy).1)
            hr
            hx0F
      simpa [hr_zero]
    · intro hr
      rcases Set.mem_singleton_iff.mp hr with rfl
      exact zero_mem_linealitySpace
  have hF_extreme_nonempty :
      (F.extremePoints ℝ).Nonempty := by
    exact
      (polyhedron_extremePoints_nonempty_iff_linealitySpace_eq_zero
        hF_polyhedron hF_nonempty).2 hF_lineality
  rcases hF_extreme_nonempty with ⟨x, hx_extreme_F⟩
  have hx_extreme_P : x ∈ P.extremePoints ℝ := by
    exact hF_exposed.isExtreme.extremePoints_subset_extremePoints hx_extreme_F
  have hx_int : x ∈ integerVectors 6 :=
    rationalVertex_mem_integerVectors hx_extreme_P
  have hxF : x ∈ F := extremePoints_subset hx_extreme_F
  rw [mem_face_set_iff] at hxF
  exact ⟨x, ⟨hxF.1, hx_int⟩, hxF.2⟩

/-- Every integral dual multiplier feasible for the all-minus-one objective
has value at least `-1`, whereas the half-valued covering multipliers attain `-2`. -/
lemma integral_dual_objective_ge_negOne
    {y : Fin 10 → ℝ}
    (hy : y ∈ LinearProgramming.rational_dual_feasible_region
      constraintMatrix negOnesObjective)
    (hyInt : y ∈ integerVectors 10) :
    y ⬝ᵥ (fun i ↦ (constraintRhs i : ℝ)) ≥ -1 := by
  -- Convert the integral feasible point to integer coordinates and let Presburger arithmetic
  -- derive the bound `y₀ + y₁ + y₂ + y₃ ≤ 1`.
  rw [mem_dual_feasible_region_negOnes_iff] at hy
  rcases hy with ⟨hyNonneg, h01, h02, h12, h03, h13, h23⟩
  rcases mem_integerVectors_iff.mp hyInt with ⟨z, rfl⟩
  have hzNonneg : ∀ i : Fin 10, 0 ≤ z i := by
    intro i
    have hi : (0 : ℝ) ≤ z i := by simpa using hyNonneg i
    exact_mod_cast hi
  have hz01 : z 0 + z 1 + z 4 = 1 := by
    have h01' : ((z 0 : ℝ) + z 1 + z 4) = 1 := by simpa using h01
    exact_mod_cast h01'
  have hz02 : z 0 + z 2 + z 5 = 1 := by
    have h02' : ((z 0 : ℝ) + z 2 + z 5) = 1 := by simpa using h02
    exact_mod_cast h02'
  have hz12 : z 1 + z 2 + z 6 = 1 := by
    have h12' : ((z 1 : ℝ) + z 2 + z 6) = 1 := by simpa using h12
    exact_mod_cast h12'
  have hz03 : z 0 + z 3 + z 7 = 1 := by
    have h03' : ((z 0 : ℝ) + z 3 + z 7) = 1 := by simpa using h03
    exact_mod_cast h03'
  have hz13 : z 1 + z 3 + z 8 = 1 := by
    have h13' : ((z 1 : ℝ) + z 3 + z 8) = 1 := by simpa using h13
    exact_mod_cast h13'
  have hz23 : z 2 + z 3 + z 9 = 1 := by
    have h23' : ((z 2 : ℝ) + z 3 + z 9) = 1 := by simpa using h23
    exact_mod_cast h23'
  have h01le : z 0 + z 1 ≤ 1 := by linarith [hz01, hzNonneg 4]
  have h02le : z 0 + z 2 ≤ 1 := by linarith [hz02, hzNonneg 5]
  have h12le : z 1 + z 2 ≤ 1 := by linarith [hz12, hzNonneg 6]
  have h03le : z 0 + z 3 ≤ 1 := by linarith [hz03, hzNonneg 7]
  have h13le : z 1 + z 3 ≤ 1 := by linarith [hz13, hzNonneg 8]
  have h23le : z 2 + z 3 ≤ 1 := by linarith [hz23, hzNonneg 9]
  have hzsum : z 0 + z 1 + z 2 + z 3 ≤ 1 := by
    omega
  -- The rhs normalizer turns the objective into the negative of that four-term sum.
  rw [constraintRhs_dot]
  have hsum_real : ((z 0 : ℝ) + z 1 + z 2 + z 3) ≤ 1 := by
    exact_mod_cast hzsum
  have hneg : -((z 0 : ℝ) + z 1 + z 2 + z 3) ≥ -1 := by
    linarith
  simpa using hneg

/-- The stacked rational `≤`-presentation of the nonnegative edge-cover
polyhedron of `K₄` is not totally dual integral. -/
theorem system_not_tdi :
    ¬ LinearProgramming.totally_dual_integral constraintMatrix constraintRhs := by
  -- Use the integral objective `c = -𝟙`, a primal optimum of value `-2`, and a fractional dual
  -- feasible point of value `-2` to contradict the existence of an integral optimal dual witness.
  rw [LinearProgramming.totally_dual_integral_iff]
  intro hTDI
  let xStar : Fin 6 → ℝ := ![(1 : ℝ), 0, 0, 0, 0, 1]
  have hxStar_mem :
      xStar ∈ rational_matrix_polyhedron
        constraintMatrix constraintRhs := by
    rw [← polyhedron_eq_rational_matrix_polyhedron]
    rw [mem_polyhedron_iff, incidenceMatrix_mulVec]
    constructor
    · intro i
      fin_cases i <;> simp [xStar, coverRhs]
    · intro i
      fin_cases i <;> simp [xStar]
  have hxStar_value :
      ((Int.cast ∘ negOnesObjective) ⬝ᵥ xStar) = -2 := by
    calc
      ((Int.cast ∘ negOnesObjective) ⬝ᵥ xStar) =
          -(xStar 0 + xStar 1 + xStar 2 + xStar 3 + xStar 4 + xStar 5) := by
        simp [negOnesObjective, dotProduct, Fin.sum_univ_six,
          add_assoc, add_comm]
      _ = -2 := by
        change -((1 : ℝ) + 0 + 0 + 0 + 0 + 1) = (-2 : ℝ)
        norm_num
  have hPrimalFinite :
      LinearProgramming.rational_primal_has_finite_optimum
        constraintMatrix
        constraintRhs
        negOnesObjective := by
    rw [LinearProgramming.rational_primal_has_finite_optimum_iff]
    refine ⟨xStar, hxStar_mem, ?_⟩
    constructor
    · refine ⟨xStar, hxStar_mem, ?_⟩
      rfl
    · intro w hw
      rcases hw with ⟨x, hx, rfl⟩
      have hx_le : ((Int.cast ∘ negOnesObjective) ⬝ᵥ x) ≤ -2 :=
        primal_objective_le_negTwo hx
      calc
        ((Int.cast ∘ negOnesObjective) ⬝ᵥ x) ≤ -2 := hx_le
        _ = ((Int.cast ∘ negOnesObjective) ⬝ᵥ xStar) := by
          symm
          exact hxStar_value
  have hDual :=
    hTDI negOnesObjective hPrimalFinite
  rw [LinearProgramming.rational_dual_has_integral_optimal_solution_iff] at hDual
  rcases hDual with ⟨yStar, hyStar, hyStarInt, hyStarLeast⟩
  let yFrac : Fin 10 → ℝ := ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2, 0, 0, 0, 0, 0, 0]
  have hyFrac_mem :
      yFrac ∈ LinearProgramming.rational_dual_feasible_region
        constraintMatrix negOnesObjective := by
    rw [mem_dual_feasible_region_negOnes_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [yFrac]
    · change (1 / 2 : ℝ) + 1 / 2 + 0 = 1
      norm_num
    · change (1 / 2 : ℝ) + 1 / 2 + 0 = 1
      norm_num
    · change (1 / 2 : ℝ) + 1 / 2 + 0 = 1
      norm_num
    · change (1 / 2 : ℝ) + 1 / 2 + 0 = 1
      norm_num
    · change (1 / 2 : ℝ) + 1 / 2 + 0 = 1
      norm_num
    · change (1 / 2 : ℝ) + 1 / 2 + 0 = 1
      norm_num
  have hyFrac_value :
      yFrac ⬝ᵥ (fun i ↦ (constraintRhs i : ℝ)) = -2 := by
    calc
      yFrac ⬝ᵥ (fun i ↦ (constraintRhs i : ℝ)) =
          -(yFrac 0 + yFrac 1 + yFrac 2 + yFrac 3) := by
        rw [constraintRhs_dot]
      _ = -2 := by
        change -((1 / 2 : ℝ) + 1 / 2 + 1 / 2 + 1 / 2) = (-2 : ℝ)
        norm_num
  have hyStar_le_negTwo :
      yStar ⬝ᵥ (fun i ↦ (constraintRhs i : ℝ)) ≤ -2 := by
    exact hyStarLeast.2 ⟨yFrac, hyFrac_mem, hyFrac_value⟩
  have hyStar_ge_negOne :
      -1 ≤ yStar ⬝ᵥ (fun i ↦ (constraintRhs i : ℝ)) :=
    integral_dual_objective_ge_negOne hyStar hyStarInt
  linarith

end ReasLib.Optimization.IntegerProgramming.K4EdgeCover
