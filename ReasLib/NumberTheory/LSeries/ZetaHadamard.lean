/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Complex.HadamardFactorization.GenusOne
public import ReasLib.NumberTheory.LSeries.RiemannXi
public import ReasLib.NumberTheory.LSeries.ZetaFiniteOrder
public import ReasLib.NumberTheory.LSeries.ZetaValues

/-!
# Normalized products for ξ and the pole-subtracted completion Λ₀

The two entire functions have different zero sets. Each is of order at
most one and nonzero at zero. A single genus-one product theorem determines
the exponential correction from the value and derivative at the origin.

See [tao246bComplexAnalysis], Theorem 22, and [titchmarsh1986].
-/

@[expose] public section

noncomputable section

open Complex Complex.Hadamard Set

/-- Products with the polynomial factor and the affine normalization
preserve the order bound for the completed zeta function. -/
theorem riemannXi_entireOfOrderAtMost_one :
    Complex.Hadamard.EntireOfOrderAtMost (1 : ℝ) riemannXi := by
  have hid := Complex.Hadamard.EntireOfOrderAtMost.id zero_le_one
  have hc := Complex.Hadamard.EntireOfOrderAtMost.const zero_le_one
  have hp := (hid.mul (hid.add (hc (-1)) zero_le_one)).mul
    completedRiemannZeta₀_entireOfOrderAtMost_one
  simpa only [riemannXi, sub_eq_add_neg, div_eq_mul_inv] using!
    (hp.add (hc 1) zero_le_one).mul (hc (2⁻¹))

theorem logDeriv_riemannXi_zero :
    logDeriv riemannXi 0 = -completedRiemannZeta₀ 0 := by
  have hd := (((((hasDerivAt_id' (0 : ℂ)).mul
    ((hasDerivAt_id' (0 : ℂ)).sub_const 1)).mul
    (differentiable_completedZeta₀ 0).hasDerivAt).add_const 1).div_const 2)
  rw [logDeriv_apply, riemannXi_zero, show deriv riemannXi 0 = _ from hd.deriv]
  simp only [Pi.mul_apply]
  ring

theorem logDeriv_riemannXi_one_sub (z : ℂ) :
    logDeriv riemannXi (1 - z) = -logDeriv riemannXi z := by
  have he : riemannXi ∘ (fun w : ℂ ↦ 1 - w) = riemannXi := funext riemannXi_one_sub
  have hd := logDeriv_comp (g := fun w : ℂ ↦ 1 - w) (x := z)
    (differentiable_riemannXi _) (by fun_prop)
  rw [he, ((hasDerivAt_id' z).const_sub 1).deriv, mul_neg_one] at hd
  rw [hd, neg_neg]

/-- The genus-one formula with an explicit exponential factor. -/
theorem riemannXi_hadamard_factorization (z : ℂ) :
    riemannXi z = 1 / 2 * exp (-completedRiemannZeta₀ 0 * z) *
      divisorCanonicalProduct 1 riemannXi univ z := by
  simpa only [riemannXi_zero, logDeriv_riemannXi_zero] using
    riemannXi_entireOfOrderAtMost_one.factorization_one (by simp [riemannXi_zero]) z

/-- The same normalization for Λ₀, with its own divisor. -/
theorem completedRiemannZeta₀_hadamard_factorization (z : ℂ) :
    completedRiemannZeta₀ z =
      completedRiemannZeta₀ 0 * exp (logDeriv completedRiemannZeta₀ 0 * z) *
        divisorCanonicalProduct 1 completedRiemannZeta₀ univ z :=
  completedRiemannZeta₀_entireOfOrderAtMost_one.factorization_one
    completedRiemannZeta₀_zero_ne_zero z
