/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.FDeriv.Inverse
public import ReasLib.Analysis.Convergence.QRate
import Mathlib.Analysis.Asymptotics.Lemmas
import ReasLib.Analysis.Normed.Operator.LowerBound
import Mathlib.Tactic.Abel

/-!
# Convergence rates from the residual of a linear model

The approximate equation at step `k` has left side `g k + B k (x (k+1) - x k)`.
The operators may differ from the derivatives of the equation being solved.
The bounds use only the convergence of these operators and the error of the
model evaluated at the limit. No quotient is formed when a residual vanishes.

## References

* W. Sun and Y. Yuan, *Optimization Theory and Methods*, §3.6 and Chapter 7, Exercise 4.
-/

public section

open Filter Asymptotics Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convergent sequence with first-order models that are consistent at a
regular zero. The values `g` and the linear parts `B` are indexed by the step. -/
structure IsRegularLinearModel (x : ℕ → E) (z : E) (g : ℕ → E)
    (B : ℕ → E →L[ℝ] E) (A : E →L[ℝ] E) : Prop where
  tendsto : Tendsto x atTop (𝓝 z)
  invertible : A.IsInvertible
  linearPart : Tendsto B atTop (𝓝 A)
  consistent : (fun k => g k - A (x k - z)) =o[atTop] (fun k => x k - z)

namespace IsRegularLinearModel

variable {x : ℕ → E} {z : E} {g : ℕ → E} {B : ℕ → E →L[ℝ] E} {A : E →L[ℝ] E}
  (h : IsRegularLinearModel x z g B A)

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

private theorem relation (k : ℕ) :
    (g k + B k (x (k+1) - x k)) - B k (x (k+1) - z) = g k - B k (x k - z) := by
  simp only [map_sub]
  abel

include h

/-- Near the regular zero the values and current errors control one another. -/
theorem value_bounds :
    g =O[atTop] (fun k => x k - z) ∧ (fun k => x k - z) =O[atTop] g :=
  compare_linearization h.invertible h.consistent

private theorem model_diff (y : ℕ → E) :
    (fun k => B k (y k) - A (y k)) =o[atTop] y := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [h.linearPart.eventually (Metric.ball_mem_nhds A hc)] with k hk
  rw [dist_eq_norm] at hk
  exact ((B k - A).le_opNorm (y k)).trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))

/-- A relative residual tending to zero characterizes superlinear convergence.
This includes sequences that reach the zero in finitely many steps. -/
theorem superlinear_iff :
    HasSuperlinearConvergenceTo x z ↔
      (fun k => g k + B k (x (k+1) - x k)) =o[atTop] g := by
  let e := fun k => x k - z
  let d := fun k => x (k+1) - z
  let r := fun k => g k + B k (x (k+1) - x k)
  obtain ⟨hv, he⟩ := h.value_bounds
  obtain ⟨hBd, hd⟩ := compare_linearization h.invertible (h.model_diff d)
  have hrem : (fun k => r k - B k (d k)) =o[atTop] e := by
    apply (h.consistent.sub (h.model_diff e)).congr_left
    intro k
    rw [show r k - B k (d k) = _ from relation (x := x) (g := g) (B := B) (z := z) k]
    dsimp only [e]
    abel
  constructor
  · intro hs
    have hd' : d =o[atTop] e :=
      isLittleO_norm_right.mp (isLittleO_norm_left.mp hs.isLittleO)
    have hr : r =o[atTop] e := (hrem.add (hBd.trans_isLittleO hd')).congr_left
      fun k => sub_add_cancel _ _
    exact hr.trans_isBigO he
  · intro hr
    have hb : (fun k => B k (d k)) =o[atTop] e :=
      ((hr.trans_isBigO hv).sub hrem).congr_left fun k => sub_sub_cancel _ _
    exact ⟨h.tendsto, (hd.trans_isLittleO hb).norm_left.norm_right⟩

/-- For any scale that bounds the model error at the limit, the same scale
bounds the next error if and only if it bounds the step residual. -/
theorem next_error_iff {s : ℕ → ℝ}
    (hmodel : (fun k => g k - B k (x k - z)) =O[atTop] s) :
    (fun k => x (k+1) - z) =O[atTop] s ↔
      (fun k => g k + B k (x (k+1) - x k)) =O[atTop] s := by
  let d := fun k => x (k+1) - z
  let r := fun k => g k + B k (x (k+1) - x k)
  obtain ⟨hBd, hd⟩ := compare_linearization h.invertible (h.model_diff d)
  have hrem : (fun k => r k - B k (d k)) =O[atTop] s :=
    hmodel.congr_left fun k => (relation k).symm
  constructor
  · intro he
    exact (hrem.add (hBd.trans he)).congr_left fun _ => sub_add_cancel _ _
  · intro hr
    exact hd.trans ((hr.sub hrem).congr_left fun _ => sub_sub_cancel _ _)

/-- Under a quadratic model error the implementable stopping tolerance
`‖g k + B k (x (k+1) - x k)‖ ≤ C * ‖g k‖²` is necessary and sufficient
for quadratic convergence. -/
theorem quadratic_iff
    (hmodel : (fun k => g k - B k (x k - z)) =O[atTop] fun k => ‖x k - z‖^2) :
    HasQuadraticConvergenceTo x z ↔
      (fun k => g k + B k (x (k+1) - x k)) =O[atTop] (fun k => ‖g k‖^2) := by
  obtain ⟨hv, he⟩ := h.value_bounds
  constructor
  · intro hq
    exact ((h.next_error_iff hmodel).mp (isBigO_norm_left.mp hq.isBigO)).trans
      (he.norm_left.norm_right.pow 2)
  · intro hr
    exact ⟨h.tendsto, ((h.next_error_iff hmodel).mpr
      (hr.trans (hv.norm_left.norm_right.pow 2))).norm_left⟩

end IsRegularLinearModel
