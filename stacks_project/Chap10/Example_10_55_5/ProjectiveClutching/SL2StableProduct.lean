/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic

public import stacks_project.Chap10.Example_10_55_5.ProjectiveClutching.MilnorLineProjective

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

section

variable (k : Type u) [Field k]

local notation "R" => Polynomial.equalEndpoint k

/-- Helper for Chap10 Example 10 55 5: the explicit diagonal path has a right inverse as a
polynomial matrix. -/
theorem equalEndpointSL2DiagonalPath_mul_inv (a : kˣ) :
    equalEndpointSL2DiagonalPath (k := k) a *
        (equalEndpointSL2DiagonalPathUnit (k := k) a).inv = 1 := by
  -- Replace the matrix path by the underlying value of the unit package, then use the unit law.
  rw [← equalEndpointSL2DiagonalPathUnit_coe (k := k) a]
  exact (equalEndpointSL2DiagonalPathUnit (k := k) a).val_inv

/-- Helper for Chap10 Example 10 55 5: the explicit diagonal path has a left inverse as a
polynomial matrix. -/
theorem equalEndpointSL2DiagonalPath_inv_mul (a : kˣ) :
    (equalEndpointSL2DiagonalPathUnit (k := k) a).inv *
        equalEndpointSL2DiagonalPath (k := k) a = 1 := by
  -- Replace the matrix path by the underlying value of the unit package, then use the unit law.
  rw [← equalEndpointSL2DiagonalPathUnit_coe (k := k) a]
  exact (equalEndpointSL2DiagonalPathUnit (k := k) a).inv_val

/-- Helper for Chap10 Example 10 55 5: the `i`-th row of a polynomial `2 × 2` matrix acts on
two polynomial-multiplication-owner coordinates by the usual dot product. -/
def equalEndpointMatrixRowAction
    (A : Matrix (Fin 2) (Fin 2) (Polynomial k)) (i : Fin 2)
    (x : equalEndpointPolynomialMulModule k × equalEndpointPolynomialMulModule k) :
    equalEndpointPolynomialMulModule k :=
  ((A i 0 * equalEndpointPolynomialMulModule.toPolynomial k x.1 +
      A i 1 * equalEndpointPolynomialMulModule.toPolynomial k x.2 : Polynomial k) :
    equalEndpointPolynomialMulModule k)

/-- Helper for Chap10 Example 10 55 5: forgetting the multiplication owner to polynomials is
injective. -/
theorem equalEndpointPolynomialMulModule_toPolynomial_injective :
    Function.Injective (equalEndpointPolynomialMulModule.toPolynomial k) := by
  -- The multiplication owner is a transparent copy of `k[X]`, so the forgetful map is identity.
  intro f g h
  exact h

/-- Helper for Chap10 Example 10 55 5: a polynomial matrix row defines an `R`-linear map on
pairs in the polynomial multiplication owner. -/
noncomputable def equalEndpointMatrixRowLinearMap
    (A : Matrix (Fin 2) (Fin 2) (Polynomial k)) (i : Fin 2) :
    equalEndpointPolynomialMulModule k × equalEndpointPolynomialMulModule k →ₗ[R]
      equalEndpointPolynomialMulModule k :=
  (Algebra.lmul R (equalEndpointPolynomialMulModule k) (A i 0)).comp
      (LinearMap.fst R (equalEndpointPolynomialMulModule k) (equalEndpointPolynomialMulModule k)) +
    (Algebra.lmul R (equalEndpointPolynomialMulModule k) (A i 1)).comp
      (LinearMap.snd R (equalEndpointPolynomialMulModule k) (equalEndpointPolynomialMulModule k))

/-- Helper for Chap10 Example 10 55 5: the linear row map evaluates as the explicit dot-product
row action. -/
theorem equalEndpointMatrixRowLinearMap_apply
    (A : Matrix (Fin 2) (Fin 2) (Polynomial k)) (i : Fin 2)
    (x : equalEndpointPolynomialMulModule k × equalEndpointPolynomialMulModule k) :
    equalEndpointMatrixRowLinearMap k A i x = equalEndpointMatrixRowAction k A i x := by
  -- This names the definitional computation so later linearity proofs do not unfold scalars.
  rfl

/-- Helper for Chap10 Example 10 55 5: composing two matrix row actions corresponds to matrix
multiplication. -/
theorem equalEndpointMatrixRowAction_mul
    (A B : Matrix (Fin 2) (Fin 2) (Polynomial k)) (i : Fin 2)
    (x : equalEndpointPolynomialMulModule k × equalEndpointPolynomialMulModule k) :
    equalEndpointMatrixRowAction k A i
        (equalEndpointMatrixRowAction k B 0 x,
          equalEndpointMatrixRowAction k B 1 x) =
      equalEndpointMatrixRowAction k (A * B) i x := by
  -- Reduce to the two rows of a `2 × 2` matrix and expand the dot products.
  apply equalEndpointPolynomialMulModule_toPolynomial_injective (k := k)
  fin_cases i
  · dsimp [equalEndpointMatrixRowAction, Matrix.mul_apply,
      equalEndpointPolynomialMulModule.toPolynomial]
    simp [Fin.sum_univ_two]
    ring
  · dsimp [equalEndpointMatrixRowAction, Matrix.mul_apply,
      equalEndpointPolynomialMulModule.toPolynomial]
    simp [Fin.sum_univ_two]
    ring

/-- Helper for Chap10 Example 10 55 5: the first row of the identity matrix returns the first
coordinate. -/
theorem equalEndpointMatrixRowAction_one_zero
    (x : equalEndpointPolynomialMulModule k × equalEndpointPolynomialMulModule k) :
    equalEndpointMatrixRowAction k (1 : Matrix (Fin 2) (Fin 2) (Polynomial k)) 0 x = x.1 := by
  -- The identity matrix has first row `(1, 0)`.
  apply equalEndpointPolynomialMulModule_toPolynomial_injective (k := k)
  simp [equalEndpointMatrixRowAction, equalEndpointPolynomialMulModule.toPolynomial]

/-- Helper for Chap10 Example 10 55 5: the second row of the identity matrix returns the second
coordinate. -/
theorem equalEndpointMatrixRowAction_one_one
    (x : equalEndpointPolynomialMulModule k × equalEndpointPolynomialMulModule k) :
    equalEndpointMatrixRowAction k (1 : Matrix (Fin 2) (Fin 2) (Polynomial k)) 1 x = x.2 := by
  -- The identity matrix has second row `(0, 1)`.
  apply equalEndpointPolynomialMulModule_toPolynomial_injective (k := k)
  simp [equalEndpointMatrixRowAction, equalEndpointPolynomialMulModule.toPolynomial]

/-- Helper for Chap10 Example 10 55 5: the inverse matrix of the diagonal path also starts at
the identity. -/
theorem equalEndpointSL2DiagonalPath_inv_eval_zero (a : kˣ) :
    ((equalEndpointSL2DiagonalPathUnit (k := k) a).inv.map (Polynomial.evalRingHom 0)) =
      1 := by
  -- Evaluate the explicit inverse product at `X = 0`; all elementary factors become identities.
  ext i j
  fin_cases i
  · fin_cases j
    · simp [equalEndpointSL2DiagonalPathUnit, equalEndpointElementaryUpperUnit,
        equalEndpointElementaryLowerUnit, equalEndpointElementaryUpper,
        equalEndpointElementaryLower]
    · simp [equalEndpointSL2DiagonalPathUnit, equalEndpointElementaryUpperUnit,
        equalEndpointElementaryLowerUnit, equalEndpointElementaryUpper,
        equalEndpointElementaryLower]
  · fin_cases j
    · simp [equalEndpointSL2DiagonalPathUnit, equalEndpointElementaryUpperUnit,
        equalEndpointElementaryLowerUnit, equalEndpointElementaryUpper,
        equalEndpointElementaryLower]
    · simp [equalEndpointSL2DiagonalPathUnit, equalEndpointElementaryUpperUnit,
        equalEndpointElementaryLowerUnit, equalEndpointElementaryUpper,
        equalEndpointElementaryLower]

/-- Helper for Chap10 Example 10 55 5: the inverse matrix of the diagonal path ends at the
inverse diagonal matrix. -/
theorem equalEndpointSL2DiagonalPath_inv_eval_one (a : kˣ) :
    ((equalEndpointSL2DiagonalPathUnit (k := k) a).inv.map (Polynomial.evalRingHom 1)) =
      !![((a⁻¹ : kˣ) : k), 0; 0, (a : k)] := by
  have ha0 : (a : k) ≠ 0 := Units.ne_zero a
  -- Evaluate the inverse elementary product at `X = 1`; the only nontrivial scalar cleanup is
  -- the unit inverse relation in the base field.
  ext i j
  fin_cases i
  · fin_cases j
    · simp [equalEndpointSL2DiagonalPathUnit, equalEndpointElementaryUpperUnit,
        equalEndpointElementaryLowerUnit, equalEndpointElementaryUpper,
        equalEndpointElementaryLower, Units.val_inv_eq_inv_val]
    · simp [equalEndpointSL2DiagonalPathUnit, equalEndpointElementaryUpperUnit,
        equalEndpointElementaryLowerUnit, equalEndpointElementaryUpper,
        equalEndpointElementaryLower, Units.val_inv_eq_inv_val]
      field_simp [ha0]
      ring
  · fin_cases j
    · simp [equalEndpointSL2DiagonalPathUnit, equalEndpointElementaryUpperUnit,
        equalEndpointElementaryLowerUnit, equalEndpointElementaryUpper,
        equalEndpointElementaryLower, Units.val_inv_eq_inv_val]
    · simp [equalEndpointSL2DiagonalPathUnit, equalEndpointElementaryUpperUnit,
        equalEndpointElementaryLowerUnit, equalEndpointElementaryUpper,
        equalEndpointElementaryLower, Units.val_inv_eq_inv_val]
      field_simp [ha0]
      ring

end
