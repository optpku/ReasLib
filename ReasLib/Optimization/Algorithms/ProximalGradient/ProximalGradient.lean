/-
Copyright (c) 2024 Shengyang Xu, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengyang Xu, Chenyi Li
-/
module
public import ReasLib.Optimization.Proximal.Real.Optimality
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Algebra.Order.WeightedPotential
public section
noncomputable section
open Set InnerProductSpace
open scoped BigOperators
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f h:E→ℝ} {L:NNReal}

/-- A proximal gradient step controls the distance potential, retaining the exact stepsize residual. -/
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

/-- An explicit proximal-gradient trajectory has a fixed-step objective comparison rate.
No selector, minimizer, continuity of the nonsmooth term or proper-space instance is needed. -/
theorem is_l_smooth_on.proximal_gradient_rate (hf:is_l_smooth_on f univ L)
    (hfc:ConvexOn ℝ univ f) (hhc:ConvexOn ℝ univ h) {a:ℝ} (ha:0<a)
    (hstep:(L:ℝ)*a ≤ 1) {x:ℕ→E}
    (hupdate:∀k,x (k+1) ∈ prox[(a • h).toEReal] (x k-a • gradient f (x k)))
    (k:ℕ) (z:E) :
    (f (x (k+1))+h (x (k+1)))-(f z+h z)  ≤  1/(2*((k:ℝ)+1)*a)*‖x 0-z‖^2 := by
  let u := fun i:ℕ => (f (x (i+1))+h (x (i+1)))-(f z+h z)
  let V := fun i:ℕ => ‖x i-z‖^2
  have hmono : Antitone (fun i=>f (x i)+h (x i)) := antitone_nat_of_succ_le (fun i=>by
    have hp := hf.proximal_gradient_step_potential hfc hhc ha.le (hupdate i) (x i)
    simp only [sub_self,norm_zero,zero_pow (by decide : 2≠0),zero_sub] at hp
    have hr := mul_nonneg (sub_nonneg.mpr hstep) (sq_nonneg ‖x (i+1)-x i‖)
    nlinarith [sq_nonneg ‖x (i+1)-x i‖])
  have hu : Antitone u := by
    intro i j hij
    exact sub_le_sub_right (hmono (Nat.add_le_add_right hij 1)) (f z+h z)
  have hp (i:ℕ) : 2*a*u i ≤ V i-V (i+1) := by
    have ht := hf.proximal_gradient_step_potential hfc hhc ha.le (hupdate i) z
    have hr := mul_nonneg (sub_nonneg.mpr hstep) (sq_nonneg ‖x (i+1)-x i‖)
    dsimp [u,V]
    linarith
  have h := hu.le_div_mul_succ_of_mul_le_sub (show 0 < 2 * a by positivity) k
    (fun i _ => hp i) (sq_nonneg ‖x (k + 1) - z‖)
  have hden : 2 * a * ((k : ℝ) + 1) = 2 * ((k : ℝ) + 1) * a := by ring
  rw [hden] at h
  simpa only [u, V, div_eq_mul_inv, one_div, one_mul, mul_comm] using h
