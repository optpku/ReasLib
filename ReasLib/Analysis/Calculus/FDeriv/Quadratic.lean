/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Integration reference: https://github.com/qinz1yang/differential-geometry
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NormNum

/-! # Fréchet derivatives of symmetric quadratic functions -/

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a quadratic map is the associated symmetric bilinear map
evaluated in its first argument. -/
public theorem hasFDerivAt_half_self (B : E →L[ℝ] E →L[ℝ] F) (hB : B.flip = B) (x : E) :
    HasFDerivAt (fun y => (1 / 2 : ℝ) • B y y) (B x) x := by
  have h := (B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).const_smul (1 / 2 : ℝ)
  simpa only [ContinuousLinearMap.comp_id, id_eq, hB, Pi.smul_def,
    ← two_smul ℝ, smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul] using h

/-- Subtracting a linear map subtracts that map from the derivative. -/
public theorem hasFDerivAt_half_self_sub (B : E →L[ℝ] E →L[ℝ] F) (hB : B.flip = B)
    (ℓ : E →L[ℝ] F) (x : E) :
    HasFDerivAt (fun y => (1 / 2 : ℝ) • B y y - ℓ y) (B x - ℓ) x :=
  (B.hasFDerivAt_half_self hB x).sub ℓ.hasFDerivAt

public theorem fderiv_half_self_sub (B : E →L[ℝ] E →L[ℝ] F) (hB : B.flip = B)
    (ℓ : E →L[ℝ] F) (x : E) :
    fderiv ℝ (fun y => (1 / 2 : ℝ) • B y y - ℓ y) x = B x - ℓ :=
  (B.hasFDerivAt_half_self_sub hB ℓ x).fderiv

/-- A quadratic polynomial realizes the prescribed value, differential and
symmetric second differential at its center. -/
public theorem second_order_polynomial_derivatives
    (x : E) (c : F) (p : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (hB : B.flip = B) :
    let P := fun y => c + p (y - x) + (1 / 2 : ℝ) • B (y - x) (y - x)
    ContDiff ℝ (⊤ : ℕ∞) P ∧ P x = c ∧
      ∀ y, fderiv ℝ P y = p + B (y - x) ∧ fderiv ℝ (fderiv ℝ P) y = B := by
  intro P
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    (contDiff_const.add (p.contDiff.comp (contDiff_id.sub contDiff_const))).add
      (((B.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply
        (contDiff_id.sub contDiff_const)).const_smul (1 / 2 : ℝ))
  have hderiv (y : E) : HasFDerivAt P (p + B (y - x)) y := by
    have hs := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
    have hlin : HasFDerivAt (fun z => c + p (z - x)) p y := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
        (p.hasFDerivAt.comp y hs).const_add c
    have hquad : HasFDerivAt (fun z => (1 / 2 : ℝ) • B (z - x) (z - x)) (B (y - x)) y := by
      exact (B.hasFDerivAt_half_self hB _).comp y hs
    exact hlin.fun_add hquad
  refine ⟨hP, by simp [P], fun y => ⟨(hderiv y).fderiv, ?_⟩⟩
  have heq : fderiv ℝ P = fun z => p + B (z - x) := funext fun z => (hderiv z).fderiv
  rw [heq]
  have hd := (B.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)).const_add p
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using hd.fderiv

end ContinuousLinearMap
