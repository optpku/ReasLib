/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.FDeriv.Inverse
public import ReasLib.Analysis.Convergence.QRate
public import ReasLib.Optimization.InexactNewton
import Mathlib.Analysis.Asymptotics.Lemmas
import ReasLib.Analysis.Normed.Operator.LowerBound
import Mathlib.Tactic.Abel

/-!
# A residual criterion for superlinear convergence

Linearize the function and the current derivative at a regular zero. Both linear
models have two-sided bounds along the sequence, even without completeness
of the ambient normed space or an a priori uniform forcing coefficient.
-/

public section

open Filter Asymptotics Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem compare_linearization {A : E →L[ℝ] E} (ha : A.IsInvertible)
    {y z : ℕ → E} (h : (fun k => z k - A (y k)) =o[atTop] y) :
    z =O[atTop] y ∧ y =O[atTop] z := by
  have h1 : (fun k => A (y k)) =O[atTop] y :=
    isBigO_iff.mpr ⟨‖A‖, Eventually.of_forall fun k => A.le_opNorm _⟩
  have h2 : y =O[atTop] (fun k => A (y k)) :=
    isBigO_iff.mpr ⟨‖A.inverse‖, Eventually.of_forall fun k =>
      A.norm_le_norm_inverse_mul_norm_apply ha _⟩
  exact ⟨(h.isBigO.add h1).congr_left (fun _ => sub_add_cancel _ _),
    (h2.trans (h.trans_isBigO h2).right_isBigO_add).congr_right (fun _ => sub_add_cancel _ _)⟩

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
  let d := fun k => x (k+1) - z
  let v := fun k => F (x k)
  have ha : A.IsInvertible := hz.2.2
  have hF : (fun k => v k - A (e k)) =o[atTop] e := by
    have h := hz.contDiffAt.differentiableAt_one.hasFDerivAt.isLittleO.comp_tendsto hx
    simpa only [Function.comp_def, hz.1, sub_zero] using h
  have ht : Tendsto B atTop (𝓝 A) :=
    (hz.contDiffAt.continuousAt_fderiv (by norm_num)).tendsto.comp hx
  have hB (y : ℕ → E) : (fun k => B k (y k) - A (y k)) =o[atTop] y := by
    apply isLittleO_iff.mpr
    intro c hc
    filter_upwards [ht.eventually (Metric.ball_mem_nhds A hc)] with k hk
    rw [dist_eq_norm] at hk
    exact ((B k - A).le_opNorm (y k)).trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  obtain ⟨hv, he⟩ := compare_linearization ha hF
  obtain ⟨hBd, hd⟩ := compare_linearization ha (hB d)
  have hrem : (fun k => r k - B k (d k)) =o[atTop] e := by
    apply (hF.sub (hB e)).congr_left
    intro k
    dsimp only [v, e, d, B]
    simp only [hi.residual_eq, hi.update, map_sub, map_add]
    abel
  rw [isLittleO_norm_left, isLittleO_norm_right]
  constructor
  · intro hr
    have hb : (fun k => B k (d k)) =o[atTop] e :=
      ((hr.trans_isBigO hv).sub hrem).congr_left fun k => sub_sub_cancel _ _
    exact ⟨hx, (hd.trans_isLittleO hb).norm_left.norm_right⟩
  · intro hs
    have hd' : d =o[atTop] e :=
      isLittleO_norm_right.mp (isLittleO_norm_left.mp hs.isLittleO)
    have hr : r =o[atTop] e := (hrem.add (hBd.trans_isLittleO hd')).congr_left
      fun k => sub_add_cancel _ _
    exact hr.trans_isBigO he
