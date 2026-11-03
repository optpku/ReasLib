/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Example_10_55_5.ProjectiveClutching.DiagonalClutching

@[expose] public section

noncomputable section

universe u v w

section

variable (k : Type u) [Field k]

local notation "R" => Polynomial.equalEndpoint k

/-- Helper for Chap10 Example 10 55 5: the standard affine generator of the endpoint-ratio
Milnor line. -/
abbrev equalEndpointLinePolynomial (u : kˣ) : equalEndpointPolynomialMulModule k :=
  ((1 + Polynomial.C ((u : k) - 1) * Polynomial.X : Polynomial k) :
    equalEndpointPolynomialMulModule k)

/-- Helper for Chap10 Example 10 55 5: the product of two affine linear polynomials has the
expected quadratic normal form. -/
private theorem polynomial_affine_mul_affine (a b : k) :
    (1 + Polynomial.C a * Polynomial.X) * (1 + Polynomial.C b * Polynomial.X) =
      1 + Polynomial.C (a + b) * Polynomial.X +
        Polynomial.C (a * b) * Polynomial.X ^ 2 := by
  -- Expand the product and collect the two linear terms into a single constant coefficient.
  simp only [left_distrib, right_distrib, one_mul, mul_one]
  rw [mul_assoc (Polynomial.C a) Polynomial.X (Polynomial.C b * Polynomial.X)]
  rw [← mul_assoc Polynomial.X (Polynomial.C b) Polynomial.X]
  rw [Polynomial.X_mul_C]
  rw [mul_assoc (Polynomial.C b) Polynomial.X Polynomial.X]
  rw [← mul_assoc (Polynomial.C a) (Polynomial.C b) (Polynomial.X * Polynomial.X)]
  rw [← Polynomial.C_mul]
  rw [← pow_two]
  have hlin :
      Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X =
        Polynomial.C (a + b) * Polynomial.X := by
    rw [← add_mul, ← Polynomial.C_add]
  rw [add_assoc (1 : Polynomial k) (Polynomial.C a * Polynomial.X)
    (Polynomial.C b * Polynomial.X + Polynomial.C (a * b) * Polynomial.X ^ 2)]
  rw [← add_assoc (Polynomial.C a * Polynomial.X) (Polynomial.C b * Polynomial.X)
    (Polynomial.C (a * b) * Polynomial.X ^ 2)]
  rw [hlin]
  rw [← add_assoc]

/-- Helper for Chap10 Example 10 55 5: multiplying `E X` by an affine generator gives
`(1 + a) E X + a E^2`, where `E = X^2 - X`. -/
private theorem polynomial_affine_mul_conductor_X (a : k) :
    (1 + Polynomial.C a * Polynomial.X) *
        ((Polynomial.X ^ 2 - Polynomial.X : Polynomial k) * Polynomial.X) =
      Polynomial.C (1 + a) *
          ((Polynomial.X ^ 2 - Polynomial.X : Polynomial k) * Polynomial.X) +
        Polynomial.C a * (Polynomial.X ^ 2 - Polynomial.X : Polynomial k) ^ 2 := by
  -- First move the extra `X` onto the conductor term, then use `E X^2 = E X + E^2`.
  have hstep :
      (1 + Polynomial.C a * Polynomial.X) *
          ((Polynomial.X ^ 2 - Polynomial.X : Polynomial k) * Polynomial.X) =
        (Polynomial.X ^ 2 - Polynomial.X : Polynomial k) * Polynomial.X +
          Polynomial.C a *
            ((Polynomial.X ^ 2 - Polynomial.X : Polynomial k) * Polynomial.X ^ 2) := by
    ring_nf
  have hconductor :
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial k) * Polynomial.X ^ 2 =
        (Polynomial.X ^ 2 - Polynomial.X : Polynomial k) * Polynomial.X +
          (Polynomial.X ^ 2 - Polynomial.X : Polynomial k) ^ 2 := by
    ring_nf
  have hcollect (P : Polynomial k) :
      P + Polynomial.C a * P = Polynomial.C (1 + a) * P := by
    rw [Polynomial.C_add, Polynomial.C_1, add_mul, one_mul]
  rw [hstep, hconductor]
  rw [mul_add]
  rw [← add_assoc]
  rw [hcollect]

/-- Helper for Chap10 Example 10 55 5: multiplying the conductor by an affine generator only
adds the displayed `E X` term. -/
private theorem polynomial_affine_mul_conductor_sub_conductor_X (a : k) :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial k) =
      (1 + Polynomial.C a * Polynomial.X) *
          (Polynomial.X ^ 2 - Polynomial.X : Polynomial k) -
        Polynomial.C a * ((Polynomial.X ^ 2 - Polynomial.X : Polynomial k) * Polynomial.X) := by
  -- This polynomial identity isolates `E` from the product of an affine generator with `E`.
  ring_nf

/-- Helper for Chap10 Example 10 55 5: every unit of the polynomial multiplication owner has an
underlying polynomial lying in the equal-endpoint subring. -/
theorem equalEndpointPolynomialMulModule_unit_toPolynomial_mem
    (x : (equalEndpointPolynomialMulModule k)ˣ) :
    equalEndpointPolynomialMulModule.toPolynomial k x ∈ R := by
  have hxunit : IsUnit (equalEndpointPolynomialMulModule.toPolynomial k x) := by
    -- The multiplication owner is definitionally `k[X]`, so a unit in the owner is a polynomial
    -- unit.
    exact ⟨x, rfl⟩
  rcases Polynomial.isUnit_iff.mp hxunit with ⟨c, _hc, hC⟩
  -- Polynomial units over a field are constants, and constants have equal endpoint values.
  rw [← hC]
  rw [Polynomial.mem_equalEndpoint]
  simp

end
