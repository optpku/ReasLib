/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Euclidean
public import ReasLib.Analysis.Calculus.Taylor
public import ReasLib.Analysis.Normed.Lp.CoordinateNorm
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered finite differences for gradients

`ReasLib.centeredGradient` forms a Euclidean gradient approximation from symmetric
difference quotients along the standard coordinate axes. On an open convex domain,
a `C²` function with `γ`-Lipschitz Hessian has a cubic remainder in the symmetric
difference, obtained by canceling the quadratic Taylor terms at opposite shifts.
For a nonzero step `h` with the required shifted points in the domain, the resulting
gradient error is at most `γ * h² / 6` in each coordinate and in the coordinate
`ℓ∞` norm.
-/

public section

noncomputable section

open EuclideanSpace
open scoped Gradient

namespace ReasLib

variable {n : ℕ}

/-- The centered finite-difference approximation of `∇ f x` with step `h`, formed from
the symmetric difference quotients in the standard Euclidean basis. -/
@[expose] def centeredGradient (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (f (x + h • basisFun (Fin n) ℝ i) -
    f (x - h • basisFun (Fin n) ℝ i)) / (2 * h))

/-- The `i`-th coordinate of the centered finite-difference gradient is the symmetric
quotient with shifts `±h` along the `i`-th standard basis vector. -/
theorem centeredGradient_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) (i : Fin n) :
    centeredGradient f x h i =
      (f (x + h • basisFun (Fin n) ℝ i) - f (x - h • basisFun (Fin n) ℝ i)) /
        (2 * h) := by
  rfl

/-- If `f` is `C²` on an open convex set `D` and its Hessian is `γ`-Lipschitz there,
then for endpoints `x ± d` in `D` the symmetric difference differs from twice the
Fréchet derivative applied to `d` by at most `2 * (((γ : ℝ) / 6) * ‖d‖ ^ 3)`. -/
theorem abs_centeredDifference_sub_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (f : E → ℝ) (x d : E) (γ : NNReal)
    (hD_open : IsOpen D) (hD_convex : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hHessianLipschitz : LipschitzOnWith γ (fun y ↦ iteratedFDeriv ℝ 2 f y) D)
    (h_add : x + d ∈ D) (h_sub : x - d ∈ D) :
    |f (x + d) - f (x - d) - 2 * fderiv ℝ f x d| ≤
      2 * (((γ : ℝ) / 6) * ‖d‖ ^ 3) := by
  -- Both endpoints lie in the convex domain, so their midpoint does as well.
  have hx : x ∈ D := by
    simpa only [midpoint_add_sub] using hD_convex.midpoint_mem h_add h_sub
  have hplus := abs_quadraticTaylorError_le_of_hessian_lipschitzOn
    (D := D) (f := f) (x := x) (d := d) (γ := γ)
    hD_open hD_convex hx hf hHessianLipschitz h_add
  have hminus := abs_quadraticTaylorError_le_of_hessian_lipschitzOn
    (D := D) (f := f) (x := x) (d := -d) (γ := γ)
    hD_open hD_convex hx hf hHessianLipschitz (by simpa only [sub_eq_add_neg] using h_sub)
  -- Negating both slots preserves the quadratic term.
  have hquad : (iteratedFDeriv ℝ 2 f x) ![-d, -d] = (iteratedFDeriv ℝ 2 f x) ![d, d] := by
    have hdiag (v : E) : (![v, v] : Fin 2 → E) = fun _ ↦ v := by
      funext j
      fin_cases j <;> rfl
    rw [hdiag (-d), hdiag d]
    simpa [Fin.prod_univ_two] using
      (iteratedFDeriv ℝ 2 f x).map_smul_univ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ d)
  rw [← sub_eq_add_neg x d, map_neg, hquad, norm_neg] at hminus
  let q : ℝ := (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![d, d]
  let rPlus : ℝ := f (x + d) - (f x + fderiv ℝ f x d + q)
  let rMinus : ℝ := f (x - d) - (f x + -fderiv ℝ f x d + q)
  -- Subtract the remainders to cancel the common constant and quadratic terms.
  have hcancel : f (x + d) - f (x - d) - 2 * fderiv ℝ f x d = rPlus - rMinus := by
    dsimp only [rPlus, rMinus]
    ring
  calc
    _ = |rPlus - rMinus| := by rw [hcancel]
    _ ≤ |rPlus| + |rMinus| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le rPlus (-rMinus)
    _ ≤ ((γ : ℝ) / 6) * ‖d‖ ^ 3 + ((γ : ℝ) / 6) * ‖d‖ ^ 3 :=
      add_le_add hplus hminus
    _ = _ := by ring

/-- If `f` is `C²` on an open convex set `D` and its Hessian is `γ`-Lipschitz there
in the ambient operator norm, the centered finite-difference approximation to its
`i`-th gradient coordinate has absolute error at most `((γ : ℝ) / 6) * h ^ 2`
for a nonzero step `h` whose two shifted points lie in `D`. -/
theorem abs_centeredGradient_sub_gradient_apply_le
    (D : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D) (hD_convex : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hHessianLipschitz : LipschitzOnWith γ (fun y ↦ iteratedFDeriv ℝ 2 f y) D)
    (hh : h ≠ 0) (i : Fin n)
    (h_add : x + h • basisFun (Fin n) ℝ i ∈ D)
    (h_sub : x - h • basisFun (Fin n) ℝ i ∈ D) :
    |(centeredGradient f x h - ∇ f x) i| ≤ ((γ : ℝ) / 6) * h ^ 2 := by
  have hgrad : fderiv ℝ f x (basisFun (Fin n) ℝ i) = (∇ f x) i := by
    simpa only [basisFun_apply] using (gradient_apply_eq_fderiv_single f x i).symm
  have hbasis_norm : ‖basisFun (Fin n) ℝ i‖ = 1 := (basisFun (Fin n) ℝ).norm_eq_one i
  have hbound := abs_centeredDifference_sub_fderiv_le D f x (h • basisFun (Fin n) ℝ i) γ
    hD_open hD_convex hf hHessianLipschitz h_add h_sub
  rw [map_smul, hgrad, smul_eq_mul, norm_smul, hbasis_norm, mul_one, Real.norm_eq_abs] at hbound
  have htwoh : 2 * h ≠ 0 := mul_ne_zero (by norm_num) hh
  have hcore :
      2 * h * (centeredGradient f x h - ∇ f x) i =
        f (x + h • basisFun (Fin n) ℝ i) - f (x - h • basisFun (Fin n) ℝ i) -
          2 * (h * (∇ f x) i) := by
    rw [PiLp.sub_apply, centeredGradient_apply, mul_sub, mul_div_cancel₀ _ htwoh]
    ring
  have hfactor :
      2 * (((γ : ℝ) / 6) * |h| ^ 3) = (2 * |h|) * (((γ : ℝ) / 6) * h ^ 2) := by
    rw [pow_succ, sq_abs]
    ring
  -- Cancel the positive factor `2 * |h|`, allowing either sign of the step.
  rw [← hcore, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hfactor] at hbound
  exact le_of_mul_le_mul_left hbound (mul_pos (by norm_num) (abs_pos.mpr hh))

/-- For a `C²` function on an open convex domain with `γ`-Lipschitz Hessian, the
coordinate `ℓ∞` error of the centered finite-difference gradient is at most
`((γ : ℝ) / 6) * h ^ 2` when `h` is nonzero and both shifts for every coordinate
lie in the domain. -/
theorem centeredGradient_sub_gradient_linfty_le
    (D : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D) (hD_convex : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hHessianLipschitz : LipschitzOnWith γ (fun y ↦ iteratedFDeriv ℝ 2 f y) D)
    (hh : h ≠ 0)
    (h_step_mem : ∀ i : Fin n,
      x + h • basisFun (Fin n) ℝ i ∈ D ∧ x - h • basisFun (Fin n) ℝ i ∈ D) :
    linftyNorm (centeredGradient f x h - ∇ f x) ≤ ((γ : ℝ) / 6) * h ^ 2 := by
  cases n with
  | zero =>
      -- In dimension zero the error vector has no coordinates.
      have hzero : centeredGradient f x h - ∇ f x = 0 := by
        ext i
        exact Fin.elim0 i
      rw [hzero, linftyNorm_eq_iSup_abs]
      simpa using (show (0 : ℝ) ≤ ((γ : ℝ) / 6) * h ^ 2 by positivity)
  | succ n' =>
      -- The coordinate `ℓ∞` norm is the finite maximum in positive dimension.
      rw [linftyNorm_eq_finset_sup'_abs]
      apply Finset.sup'_le
      intro i _
      exact abs_centeredGradient_sub_gradient_apply_le
        D f x h γ hD_open hD_convex hf hHessianLipschitz hh i (h_step_mem i).1 (h_step_mem i).2

end ReasLib
