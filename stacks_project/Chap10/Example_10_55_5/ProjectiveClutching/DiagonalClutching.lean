/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Example_10_55_5.ProjectiveClutching.VectorTransvections

@[expose] public section

noncomputable section

universe u v w

section

variable (k : Type u) [Field k]

local notation "R" => Polynomial.equalEndpoint k

/-- Helper for Chap10 Example 10 55 5: the one-coordinate vector clutching condition is exactly
the existing Milnor line endpoint-ratio condition. -/
theorem equalEndpointVectorClutchingCondition_punit_iff
    (u : kˣ) (x : PUnit → equalEndpointPolynomialMulModule k) :
    equalEndpointVectorClutchingCondition (k := k) (fun _ _ : PUnit => (u : k)) x ↔
      equalEndpointLineCondition k u (x PUnit.unit : Polynomial k) := by
  -- In one coordinate, the matrix row sum has just the single endpoint-ratio term.
  constructor
  · intro hx
    unfold equalEndpointVectorClutchingCondition at hx
    unfold equalEndpointLineCondition
    simpa using hx PUnit.unit
  · intro hx i
    cases i
    unfold equalEndpointLineCondition at hx
    simpa [equalEndpointVectorClutchingCondition] using hx

/-- Helper for Chap10 Example 10 55 5: diagonal vector clutching conditions decouple into the
coordinatewise endpoint-ratio equations. -/
theorem equalEndpointVectorClutchingCondition_diagonal_iff
    {n : Type u} [Fintype n] [DecidableEq n]
    (D : n → k) (x : n → equalEndpointPolynomialMulModule k) :
    equalEndpointVectorClutchingCondition (k := k) (Matrix.diagonal D) x ↔
      ∀ i : n, Polynomial.eval 1 (x i : Polynomial k) =
        D i * Polynomial.eval 0 (x i : Polynomial k) := by
  -- The diagonal matrix kills every off-diagonal summand in the endpoint row equation.
  constructor
  · intro hx i
    have h := hx i
    simpa [equalEndpointVectorClutchingCondition, Matrix.diagonal] using h
  · intro hx i
    have h := hx i
    simpa [equalEndpointVectorClutchingCondition, Matrix.diagonal] using h

/-- Helper for Chap10 Example 10 55 5: diagonal clutching by units is exactly the
coordinatewise Milnor line endpoint-ratio condition. -/
theorem equalEndpointVectorClutchingCondition_diagonal_units_iff
    {n : Type u} [Fintype n] [DecidableEq n]
    (D : n → kˣ) (x : n → equalEndpointPolynomialMulModule k) :
    equalEndpointVectorClutchingCondition (k := k)
        (Matrix.diagonal fun i : n => (D i : k)) x ↔
      ∀ i : n, equalEndpointLineCondition k (D i) (x i : Polynomial k) := by
  -- Reduce the diagonal vector equation to one row at a time, then unfold the rank-one line
  -- condition on each coordinate.
  simpa [equalEndpointLineCondition] using
    (equalEndpointVectorClutchingCondition_diagonal_iff (k := k)
      (D := fun i : n => (D i : k)) x)

/-- Helper for Chap10 Example 10 55 5: every diagonal entry of a diagonal matrix with nonzero
determinant is nonzero. -/
theorem equalEndpointVectorClutching_diagonalEntry_ne_zero
    {n : Type u} [Fintype n] [DecidableEq n]
    {D : n → k} (hdet : (Matrix.diagonal D).det ≠ 0) (i : n) :
    D i ≠ 0 := by
  -- The determinant of a diagonal matrix is the product of its entries, so product nonvanishing
  -- gives each entry nonvanishing.
  have hprod : (∏ i, D i) ≠ 0 := by
    simpa [Matrix.det_diagonal] using hdet
  exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)

/-- Helper for Chap10 Example 10 55 5: a diagonal matrix with unit entries has nonzero
determinant. -/
theorem equalEndpointVectorClutching_diagonalUnits_det_ne_zero
    {n : Type u} [Fintype n] [DecidableEq n]
    (D : n → kˣ) :
    (Matrix.diagonal fun i : n => (D i : k)).det ≠ 0 := by
  -- The diagonal determinant is a product of units, hence cannot vanish.
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (D i).ne_zero

end
