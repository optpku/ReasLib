/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Order.WeightedPotential
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Proximal.RealValued.Optimality

/-!
# A one-step proximal-gradient potential inequality

For real-valued convex summands, a forward gradient step followed by a proximal step
bounds the composite objective gap to any comparison point by a drop in squared
distance to that point. The inequality retains a squared-step correction weighted by
`1 - L a`, where `L` is the smoothness constant and `a` is the step size.
-/

@[expose] public section

noncomputable section

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f h : E → ℝ} {L : NNReal}

theorem is_l_smooth_on.proximal_gradient_step_potential (hf:is_l_smooth_on f univ L)
    (hfc:ConvexOn ℝ univ f) (hhc:ConvexOn ℝ univ h) {a:ℝ} (ha:0 ≤ a)
    {x y:E} (hy:y ∈ prox[(a • h).toEReal] (x-a • gradient f x)) (z:E) :
    2*a*((f y+h y)-(f z+h z))  ≤  ‖x-z‖^2-‖y-z‖^2-(1-(L:ℝ)*a)*‖y-x‖^2 := by
  have hu := hf.upper_bound convex_univ (mem_univ x) (mem_univ y)
  rw [(hf.1 x (mem_univ x)).hasGradientAt.hasFDerivAt.fderiv] at hu
  simp only [toDual_apply_apply] at hu
  have hs := hfc.firstOrder_of_hasFDerivAt
    (hf.1 x (mem_univ x)).hasGradientAt.hasFDerivAt (mem_univ x) (mem_univ z)
  simp only [toDual_apply_apply] at hs
  have hfdiff : f y-f z ≤ inner ℝ (gradient f x) (y-z)+(L:ℝ)/2*‖y-x‖^2 := by
    simp only [inner_sub_right] at hu hs ⊢
    linarith
  have hm := mul_le_mul_of_nonneg_left hfdiff ha
  have hk := (mem_prox_toEReal_iff_dual_subgradient (f:=a • h) (ConvexOn.smul ha hhc)).mp hy
  rw [← subdifferentialWithinAt_univ,mem_subdifferentialWithinAt] at hk
  have hk' := hk z (mem_univ z)
  simp only [Pi.smul_apply,smul_eq_mul,toDualMap_apply_apply] at hk'
  have hv : x-a • gradient f x-y=(x-y)-a • gradient f x := by abel
  have hhdiff : a*(h y-h z) ≤ inner ℝ (x-y) (y-z)-a*inner ℝ (gradient f x) (y-z) := by
    rw [hv,inner_sub_left,real_inner_smul_left,← neg_sub y z,
      inner_neg_right,inner_neg_right] at hk'
    linarith
  have he : x-z=(x-y)+(y-z) := by abel
  have hn : ‖x-z‖^2=‖y-x‖^2+2*inner ℝ (x-y) (y-z)+‖y-z‖^2 := by
    rw [he,norm_add_sq_real,norm_sub_rev x y]
  nlinarith [hm,hhdiff]

/- An explicit proximal-gradient trajectory has a fixed-step objective comparison rate.
No selector, minimizer, continuity of the nonsmooth term or proper-space instance is needed. -/

end
