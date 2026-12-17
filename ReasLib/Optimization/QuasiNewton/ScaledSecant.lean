/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods:
Nonlinear Programming, Theorems 5.4.4 and 5.4.7.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Superlinear convergence for scaled secant steps

A directional approximation to the derivative suffices for the normalized
error estimate. The proof uses differentiability only at the root.
-/

public section

open Filter Topology

namespace QuasiNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coercive quadratic form controls the norm of the image. -/
theorem lower_bound_of_quadratic {A : E →L[ℝ] E} {c : ℝ}
    (hA : ∀ u : E, c * ‖u‖ ^ 2 ≤ inner ℝ u (A u)) (u : E) :
    c * ‖u‖ ≤ ‖A u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
  rw [mul_assoc, ← sq, mul_comm ‖A u‖]
  exact (hA u).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))

private theorem times_ratio (x y : E) (h : x = 0 → y = 0) :
    ‖y‖ / ‖x‖ * ‖x‖ = ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx, h hx]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)

/-- A single step estimate that keeps the directional error on the actual displacement. -/
theorem scaled_secant_bound (x y z g : E) (A B : E →L[ℝ] E)
    (α c : ℝ) (hA : ∀ u : E, c * ‖u‖ ≤ ‖A u‖)
    (h : B (y - x) = -α • g) (hz : x = z → g = 0) :
    c * ‖y - z‖ ≤
      (‖(B - A) (y - x)‖ / ‖y - x‖) * (‖y - z‖ + ‖x - z‖) +
      (|1 - α| * ‖A‖ + |α| * (‖g - A (x - z)‖ / ‖x - z‖)) * ‖x - z‖ := by
  have hid : A (y - z) =
      -((B - A) (y - x)) + ((1 - α) • A (x - z) - α • (g - A (x - z))) := by
    rw [ContinuousLinearMap.sub_apply, h, neg_smul, sub_smul, one_smul, smul_sub,
      map_sub, map_sub, map_sub]
    abel
  have hb : ‖(B - A) (y - x)‖ ≤
      ‖(B - A) (y - x)‖ / ‖y - x‖ * (‖y - z‖ + ‖x - z‖) := by
    have he := times_ratio (y - x) ((B - A) (y - x)) (by intro he; simp [he])
    exact he.ge.trans (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev z x] using norm_sub_le_norm_sub_add_norm_sub y z x)
      (by positivity))
  have he := times_ratio (x - z) (g - A (x - z))
    (by intro he; simp [he, hz (sub_eq_zero.mp he)])
  apply (hA _).trans
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add (by simpa only [norm_neg] using hb) ?_)
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, mul_assoc, mul_assoc,
    he]
  exact add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (abs_nonneg _)) le_rfl

/-- For a convergent scaled quasi-Newton run with a root as limit, the
Dennis–Moré secant condition and step sizes tending to one imply that
the ratio of successive errors tends to zero. -/
theorem tendsto_error_ratio_of_scaled_secant
    {F : E → E} {x : ℕ → E} {z : E} {A : E →L[ℝ] E}
    {B : ℕ → E →L[ℝ] E} {α : ℕ → ℝ}
    (hF : HasFDerivAt F A z) (hz : F z = 0) (hx : Tendsto x atTop (𝓝 z))
    {c : ℝ} (hc : 0 < c) (hA : ∀ u : E, c * ‖u‖ ≤ ‖A u‖)
    (hu : ∀ᶠ k in atTop, B k (x (k + 1) - x k) = -α k • F (x k))
    (he : Tendsto (fun k ↦ ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖)
      atTop (𝓝 0))
    (hα : Tendsto α atTop (𝓝 1)) :
    Tendsto (fun k ↦ ‖x (k + 1) - z‖ / ‖x k - z‖) atTop (𝓝 0) := by
  let e (k : ℕ) := ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖
  let r (k : ℕ) := ‖F (x k) - A (x k - z)‖ / ‖x k - z‖
  let d (k : ℕ) := |1 - α k| * ‖A‖ + |α k| * r k
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Function.comp_def, hz, sub_zero] using!
      (hF.isLittleO.comp_tendsto hx).norm_norm.tendsto_div_nhds_zero
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d] using!
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hα).abs.mul_const ‖A‖).add (hα.abs.mul hr)
  have he' : Tendsto e atTop (𝓝 0) := he
  have hb : Tendsto (fun k ↦ (e k + d k) / (c - e k)) atTop (𝓝 0) := by
    simpa using! (he'.add hd).div (tendsto_const_nhds.sub he') (by simpa using hc.ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hu, he'.eventually (gt_mem_nhds hc)] with k hk hkc
  have hp : 0 < c - e k := sub_pos.mpr hkc
  by_cases hxk : x k = z
  · simp only [hxk, sub_self, norm_zero, div_zero]
    unfold d r e
    exact div_nonneg (by positivity) hp.le
  rw [div_le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxk)) hp]
  have hm : c * ‖x (k + 1) - z‖ ≤
      e k * (‖x (k + 1) - z‖ + ‖x k - z‖) + d k * ‖x k - z‖ :=
    scaled_secant_bound _ _ _ _ _ _ _ _ hA hk (fun h ↦ h ▸ hz)
  linarith only [hm]

end QuasiNewton
