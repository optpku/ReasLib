import ReasLib
import experiment.«optlib-merge».tests.NonconvexProximalRecovery
noncomputable section
open Set
-- A concave quadratic still has a proximal minimizer; convexity of f is not assumed.
example : (-1 : ℝ) ∈ innerProductFrechetSubdifferentialAt (fun t : ℝ => -(t^2)/4) 2 := by
  have hp : (2 : ℝ) ∈ prox[(fun t : ℝ => -(t^2)/4).toEReal] 1 := by
    rw [mem_prox_toEReal_iff]
    intro u _
    change -((2 : ℝ)^2)/4+‖(2 : ℝ)-1‖^2/2 ≤ -(u^2)/4+‖u-1‖^2/2
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (u-2)]
  convert sub_mem_innerProductFrechetSubdifferentialAt_of_mem_prox hp using 1 <;> norm_num
-- Arbitrary inner spaces, with no completeness, also give limiting necessary supports.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x y : E} (h : x ∈ prox[f.toEReal] y) :
    y-x ∈ innerProductLimitingSubdifferentialAt f x :=
  innerProductFrechetSubdifferentialAt_subset_limiting f x
    (sub_mem_innerProductFrechetSubdifferentialAt_of_mem_prox h)
-- The scaled old proximal relation composes with the old limiting recovery.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x u : E} {c : ℝ}
    (h : OptlibRecovery.ProxViews.prox_prop (c • f) u x) (hc : 0 < c) :
    c⁻¹ • (u-x) ∈ OptlibRecovery.Frechet.subdifferential f x :=
  OptlibRecovery.Frechet.subdifferential_subset f x
    (OptlibRecovery.Frechet.f_subdiff_smul_prox h hc)
