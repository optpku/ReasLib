/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivative of the inverse Hessian

For a real-valued function on a real Hilbert space that is `C³` at a point
with invertible Hessian, the inverse-Hessian field is Fréchet differentiable
there. In direction `h` its derivative is `-H⁻¹ (DH[h]) H⁻¹`, where `H` is
the Hessian at the point and multiplication denotes operator composition.
-/

public section

open ContinuousLinearMap

/-- At a point where a real-valued function on a real Hilbert space is `C³` and its
Hessian is invertible, the inverse-Hessian field is Fréchet differentiable. Its derivative
in direction `h` is the negative composition of the inverse Hessian, the Hessian derivative
in direction `h`, and the inverse Hessian. -/
theorem ContDiffAt.hasFDerivAt_hessian_inverse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (hinv : (hessian f x).IsInvertible) :
    ∃ D : E →L[ℝ] (E →L[ℝ] E),
      HasFDerivAt (fun y ↦ (hessian f y).inverse) D x ∧
      ∀ h, D h = -((hessian f x).inverse.comp
        ((fderiv ℝ (hessian f) x h).comp (hessian f x).inverse)) := by
  obtain ⟨e, he⟩ := hinv
  let u := (ContinuousLinearEquiv.unitsEquiv ℝ E).symm e
  have hu : (u : E →L[ℝ] E) = hessian f x := he
  have huinv : (↑u⁻¹ : E →L[ℝ] E) = (hessian f x).inverse := by
    rw [← Ring.inverse_unit u, hu, ringInverse_eq_inverse]
  have houter := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [ringInverse_eq_inverse, hu] at houter
  refine ⟨_, houter.comp x (hessian_hasFDerivAt_of_contDiffAt hf), ?_⟩
  intro h
  simp only [comp_apply, neg_apply, mulLeftRight_apply, huinv, mul_assoc]
  rfl
