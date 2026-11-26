/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Function
import ReasLib.Order.Sublevel

public section

universe u

namespace ConvexOn

/-- Let `u` be a change of variables and `φ` a convex function on a real normed space.
If `u.symm` is differentiable on the weak sublevel set of `φ` at `φ (u x0)` and its
within-set derivative has norm at most `σ` there, then points `x` and `y` in the
weak sublevel set of `φ ∘ u` at `(φ ∘ u) x0` satisfy
`‖x - y‖ ≤ σ * ‖u x - u y‖`. -/
theorem norm_sub_le_mul_norm_image_sub_of_mem_sublevel
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E ≃ E) (φ : E → ℝ) (x0 : E)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hdiff : DifferentiableOn ℝ u.symm (φ ⁻¹' Set.Iic (φ (u x0))))
    (σ : ℝ)
    (hσ : ∀ ⦃z : E⦄, z ∈ φ ⁻¹' Set.Iic (φ (u x0)) →
      ‖fderivWithin ℝ u.symm (φ ⁻¹' Set.Iic (φ (u x0))) z‖ ≤ σ)
    {x y : E}
    (hx : x ∈ (φ ∘ u) ⁻¹' Set.Iic ((φ ∘ u) x0))
    (hy : y ∈ (φ ∘ u) ⁻¹' Set.Iic ((φ ∘ u) x0)) :
    ‖x - y‖ ≤ σ * ‖u x - u y‖ := by
  have hs : Convex ℝ (φ ⁻¹' Set.Iic (φ (u x0))) := by
    simpa only [levelSet_eq_setOf, Set.sep_univ] using hφ_convex.convex_le (φ (u x0))
  have hxS : u x ∈ φ ⁻¹' Set.Iic (φ (u x0)) := hx
  have hyS : u y ∈ φ ⁻¹' Set.Iic (φ (u x0)) := hy
  -- The segment between the images stays in the convex sublevel. Apply the
  -- mean-value inequality there and recover the original points using the inverse.
  simpa only [Equiv.symm_apply_apply] using
    hs.norm_image_sub_le_of_norm_fderivWithin_le hdiff (fun _ hz => hσ hz) hyS hxS

end ConvexOn
