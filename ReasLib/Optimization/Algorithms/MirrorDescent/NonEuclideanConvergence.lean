/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
module
public import ReasLib.Optimization.Algorithms.MirrorDescent.NonEuclideanGradientMethod
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Series.SummationByParts
public import Mathlib.Data.Real.Sqrt
public section
noncomputable section
open Set Filter Topology
namespace NonEuclideanGradientMethod
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unit-ball directions attaining the norm of a continuous real functional.
Membership is the geometry needed by the counterpart oracle; membership in an
arbitrary target set alone does not imply descent. -/
@[expose] def normingDirections (p : StrongDual ℝ E) : Set E :=
  {v | ‖v‖ ≤ 1 ∧ p v = ‖p‖}

variable {f : E → ℝ} {counterpart : ℕ → E → E} {L : NNReal} {x0 : E}
local notation "x" => iterate f counterpart (fun _ => (L : ℝ)) x0

/-- A genuine norming counterpart produces sufficient decrease for the actual
non-Euclidean gradient recursion. The quadratic model comes from smoothness. -/
theorem iterate_descent (hf : is_l_smooth_on f univ L) (hL : 0 < L)
    (hadm : IsAdmissible (fun u => normingDirections (fderiv ℝ f u))
      f counterpart (fun _ => (L : ℝ)) x0) (k : ℕ) :
    f (x (k+1)) ≤ f (x k)-‖fderiv ℝ f (x k)‖^2/(2*(L : ℝ)) := by
  let v := counterpart k (x k)
  let p := fderiv ℝ f (x k)
  have hv : ‖v‖ ≤ 1 ∧ p v=‖p‖ := counterpart_mem hadm k
  have hu := hf.upper_bound convex_univ (mem_univ (x k)) (mem_univ (x (k+1)))
  have he : x (k+1)-x k = -(‖p‖/(L : ℝ)) • v := by
    rw [iterate_succ]
    dsimp [p, v]
    module
  rw [he] at hu
  simp only [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hu
  rw [hv.2] at hu
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v, hv.1]
  have hm := mul_le_mul_of_nonneg_left hv2
    (show 0 ≤ (L : ℝ)/2*(‖p‖/(L : ℝ))^2 by positivity)
  have heq : ‖p‖/(L : ℝ)*‖p‖-(L : ℝ)/2*(‖p‖/(L : ℝ))^2 =
      ‖p‖^2/(2*(L : ℝ)) := by field_simp; ring
  change f (x (k+1)) ≤ f (x k)-‖p‖^2/(2*(L : ℝ))
  nlinarith

/-- Bounded-below smooth non-Euclidean gradient descent has square-summable
derivative norms. No convexity or finite dimension is required. -/
theorem iterate_summable_fderiv_sq (hf : is_l_smooth_on f univ L) (hL : 0 < L)
    (hadm : IsAdmissible (fun u => normingDirections (fderiv ℝ f u))
      f counterpart (fun _ => (L : ℝ)) x0) (hlower : BddBelow (range f)) :
    Summable (fun k => ‖fderiv ℝ f (x k)‖^2) := by
  obtain ⟨A, hA⟩ := hlower
  apply Real.summable_of_nonneg_of_le_sub (V := fun k => 2*(L : ℝ)*f (x k))
    (L := 2*(L : ℝ)*A)
    (fun k => mul_le_mul_of_nonneg_left (hA (mem_range_self (x k))) (by positivity))
    (fun _ => sq_nonneg _)
  intro k
  have h := iterate_descent hf hL hadm k
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(L : ℝ) by positivity)
  have he : 2*(L : ℝ)*(‖fderiv ℝ f (x k)‖^2/(2*(L : ℝ))) = ‖fderiv ℝ f (x k)‖^2 := by
    field_simp
  nlinarith

/-- The derivative along the actual recursion tends to zero; this stationarity
conclusion is derived from smoothness and the update, rather than assumed. -/
theorem iterate_fderiv_tendsto_zero (hf : is_l_smooth_on f univ L) (hL : 0 < L)
    (hadm : IsAdmissible (fun u => normingDirections (fderiv ℝ f u))
      f counterpart (fun _ => (L : ℝ)) x0) (hlower : BddBelow (range f)) :
    Tendsto (fun k => fderiv ℝ f (x k)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using (iterate_summable_fderiv_sq hf hL hadm hlower).tendsto_atTop_zero.sqrt

/-- Every norm cluster point of the actual trajectory is stationary. -/
theorem fderiv_eq_zero_of_mapClusterPt (hf : is_l_smooth_on f univ L) (hL : 0 < L)
    (hadm : IsAdmissible (fun u => normingDirections (fderiv ℝ f u))
      f counterpart (fun _ => (L : ℝ)) x0) (hlower : BddBelow (range f))
    {p : E} (hp : MapClusterPt p atTop x) : fderiv ℝ f p = 0 := by
  obtain ⟨φ, hφ, hpφ⟩ := hp.tendsto_subseq
  have hc : Continuous (fun u => fderiv ℝ f u) := (lipschitzOnWith_univ.mp hf.2).continuous
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp hpφ)
    ((iterate_fderiv_tendsto_zero hf hL hadm hlower).comp hφ.tendsto_atTop)

end NonEuclideanGradientMethod
