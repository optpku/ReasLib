/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Convex.FirstOrder.Gradient
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Hessian quadratic form on a feasible segment

The result also handles boundary points where a within-derivative need not
determine an ambient derivative. It uses Lean's totalized gradient and Hessian.
-/

public section

open Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace ConvexOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {Q : Set E} {x y : E}

private theorem right_deriv_nonneg {g : ℝ → ℝ} {a : ℝ} (hg : HasDerivAt g a 0)
    {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), P t)
    (hmono : ∀ s t, P s → P t → s < t → g s ≤ g t) : 0 ≤ a := by
  apply ge_of_tendsto hg.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, hp] with t ht hpt
  simp only [smul_eq_mul, zero_add]
  change 0 < t at ht
  refine mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr ?_)
  apply le_of_tendsto (hg.continuousAt.continuousWithinAt (s := Ioi 0))
  filter_upwards [hp, Ioo_mem_nhdsGT ht] with s hps hs using hmono s t hps hpt hs.2

/-- The ambient Hessian of a convex function is nonnegative along every feasible
chord. If the gradient has a nonzero derivative along the chord, then the
gradient is nonzero on a short punctured segment. At all those points the
function must be differentiable, so one can compare its two supporting planes. -/
theorem hessian_chord_nonneg (hf : ConvexOn ℝ Q f) (hx : x ∈ Q) (hy : y ∈ Q) :
    0 ≤ ⟪hessian f x (y - x), y - x⟫ := by
  by_cases hg : DifferentiableAt ℝ (∇ f) x
  swap
  · simp [hessian_def, fderiv_zero_of_not_differentiableAt hg]
  let d := y - x
  let z := fun t : ℝ => x + t • d
  let g := fun t => ⟪∇ f (z t), d⟫
  have hz : HasDerivAt z d 0 := by
    simpa [z] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hg0 : DifferentiableAt ℝ (∇ f) (z 0) := by simpa [z] using hg
  have ha : HasDerivAt g ⟪hessian f x d, d⟫ 0 := by
    have hg' : HasDerivAt (fun t => ∇ f (z t)) (hessian f x d) 0 := by
      simpa only [Function.comp_def, show z 0 = x by simp [z], hessian_def] using
        hg0.hasFDerivAt.comp_hasDerivAt 0 hz
    simpa only [inner_zero_right, zero_add] using hg'.inner ℝ (hasDerivAt_const (0:ℝ) d)
  by_cases h0 : ⟪hessian f x d,d⟫ = 0
  · exact h0.ge
  have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≠ 0 :=
    (ha.eventually_ne h0).filter_mono (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht))
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ Q ∧ DifferentiableAt ℝ f (z t) := by
    filter_upwards [hne, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by exact zero_lt_one)] with t ht ht'
    constructor
    · simpa [z, d, AffineMap.lineMap_apply_module', add_comm] using
        hf.1.lineMap_mem hx hy (mem_Icc_of_Ioo ht')
    · by_contra hi
      exact ht (by simp only [g, gradient_eq_zero_of_not_differentiableAt hi, inner_zero_left])
  refine right_deriv_nonneg ha hev ?_
  intro s t hs ht hst
  have hs' := hf.lower_tangent_plane_of_hasGradientWithinAt _ hs.1 (∇ f (z s))
    hs.2.hasGradientAt.hasFDerivAt.hasFDerivWithinAt _ ht.1
  have ht' := hf.lower_tangent_plane_of_hasGradientWithinAt _ ht.1 (∇ f (z t))
    ht.2.hasGradientAt.hasFDerivAt.hasFDerivWithinAt _ hs.1
  have e : z t - z s = (t-s) • d := by unfold z; module
  rw [e, real_inner_smul_right] at hs'
  rw [← neg_sub, e, inner_neg_right, real_inner_smul_right] at ht'
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hst)
  dsimp only [g]
  linarith only [hs',ht']

end ConvexOn
