/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.FDeriv.Inverse
public import ReasLib.Analysis.Convergence.QRate
public import ReasLib.Optimization.InexactNewton
import Mathlib.Analysis.Asymptotics.Lemmas
import ReasLib.Optimization.InexactNewton.ModelResidual

/-!
# A residual criterion for superlinear convergence

Linearize the function and the current derivative at a regular zero. Both linear
models have two-sided bounds along the sequence, even without completeness
of the ambient normed space or an a priori uniform forcing coefficient.
-/

public section

open Filter Asymptotics Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sun–Yuan 3.6.4. For a converging inexact Newton iteration at a regular zero,
the residual is small relative to the function value exactly when the errors
converge superlinearly. The criterion includes exact hits of the root. -/
theorem IsInexactNewtonSequence.residual_isLittleO_iff_superlinear
    {F : E → E} {z : E} {x s r : ℕ → E} {η : ℕ → ℝ}
    (hi : IsInexactNewtonSequence F x s r η) (hz : IsRegularZero F z)
    (hx : Tendsto x atTop (𝓝 z)) :
    ((fun k => ‖r k‖) =o[atTop] fun k => ‖F (x k)‖) ↔ HasSuperlinearConvergenceTo x z := by
  let A := fderiv ℝ F z
  let B := fun k => fderiv ℝ F (x k)
  let e := fun k => x k - z
  have ha : A.IsInvertible := hz.2.2
  have hF : (fun k => F (x k) - A (e k)) =o[atTop] e := by
    have h := hz.contDiffAt.differentiableAt_one.hasFDerivAt.isLittleO.comp_tendsto hx
    simpa only [Function.comp_def, hz.1, sub_zero] using h
  have ht : Tendsto B atTop (𝓝 A) :=
    (hz.contDiffAt.continuousAt_fderiv (by norm_num)).tendsto.comp hx
  have hm : IsRegularLinearModel x z (fun k => F (x k)) B A := ⟨hx, ha, ht, hF⟩
  have hr : r = fun k => F (x k) + B k (x (k + 1) - x k) := by
    funext k
    simp only [hi.residual_eq, hi.update, add_sub_cancel_left, B]
    exact add_comm _ _
  rw [hr, isLittleO_norm_left, isLittleO_norm_right]
  exact hm.superlinear_iff.symm
