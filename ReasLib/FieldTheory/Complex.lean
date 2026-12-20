/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Examples/Stacks09FI.lean
  StacksCore/LinearAlgebra/Complex/FiniteDimensional.lean
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.AdjoinRoot
import ReasLib.Tactic.StacksAttribute

/-! # The complex numbers over the real and rational fields -/

@[expose] public section

namespace Complex

/-- The complex numbers form a quadratic extension of the real numbers. -/
instance isQuadraticExtension : Algebra.IsQuadraticExtension ℝ ℂ where
  finrank_eq_two' := Complex.finrank_real_complex

end Complex


open Polynomial Complex

add_to_stacks 09FI "second part" Polynomial.instEuclideanDomain

/-- `ℂ` has a basis over `ℝ` given by powers of `I` with exponent less than two. -/
@[simps] noncomputable def PowerBasis.realComplex : PowerBasis ℝ ℂ where
  gen := I
  dim := 2
  basis := basisOneI
  basis_eq_pow := by simp

/-- The polynomial `X^2 + 1` is irreducible over `ℝ`. -/
theorem Real.irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : ℝ[X]) := by
  rw [← C_1, ← neg_neg 1, map_neg, ← sub_eq_add_neg,
    X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
  intro x
  nlinarith

@[simp] theorem Complex.minpoly_I : minpoly ℝ I = X ^ 2 + 1 := .symm <|
  minpoly.eq_of_irreducible_of_monic Real.irreducible_X_sq_add_one (by simp)
    (monic_X_pow_add_C _ (by grind))

/-- **Stacks 09FI**.
The complex numbers are realized as the quotient of `ℝ[X]` by the maximal ideal `(X^2 + 1)`,
expressed as the `ℝ`-algebra isomorphism `AdjoinRoot (X^2 + 1) ≃ₐ[ℝ] ℂ`. -/
@[stacks 09FI "fifth part"]
noncomputable def Complex.adjoinRootAlgEquiv : AdjoinRoot (X ^ 2 + 1 : ℝ[X]) ≃ₐ[ℝ] ℂ :=
  AdjoinRoot.equiv' _ PowerBasis.realComplex (by simp) (by simp)

add_to_stacks 09GD Complex.instFiniteDimensionalReal

open Cardinal IntermediateField

/-- Any set generating the complex field over the rationals has cardinality continuum. -/
@[stacks 09G0]
theorem Complex.cardinalMk_of_adjoin_Rat_eq_top {s : Set ℂ} (hs : adjoin ℚ s = ⊤) : #s = 𝔠 := by
  rw [← mk_complex]
  refine le_antisymm (mk_set_le s) ?_
  have := cardinalMk_adjoin_le ℚ s
  rw [hs, ← SetLike.coe_sort_coe] at this
  simpa [not_le_of_gt aleph0_lt_continuum]
