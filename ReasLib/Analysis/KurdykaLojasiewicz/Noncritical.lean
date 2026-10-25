/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import ReasLib.Analysis.KurdykaLojasiewicz.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.ClosedGraph
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public section
open Set Filter Topology
/-- Near a noncritical value-matched graph point, limiting slopes stay uniformly positive. -/
theorem exists_pos_le_infEDist_innerProductLimitingSubdifferentialAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {x : E}
    (hx : (0 : E) ∉ innerProductLimitingSubdifferentialAt f x) :
    ∃ c > 0, ∀ u, ‖u-x‖+‖f u-f x‖ < c →
      ENNReal.ofReal c ≤ Metric.infEDist 0 (innerProductLimitingSubdifferentialAt f u) := by
  let S := {p : E × ℝ × E |
    p.2.1 = f p.1 ∧ p.2.2 ∈ innerProductFrechetSubdifferentialAt f p.1}
  have hp : (x,f x,(0 : E)) ∉ closure S :=
    fun h => hx (mem_innerProductLimitingSubdifferentialAt_iff_mem_closure.mpr h)
  obtain ⟨c,hc,hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hp)
  refine ⟨c,hc,fun u hu => Metric.le_infEDist.mpr ?_⟩
  intro v hv
  rw [edist_dist,dist_zero_left]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hsmall
  have hq : (u,f u,v) ∈ Metric.ball (x,f x,(0 : E)) c := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    simp only [dist_eq_norm,sub_zero]
    exact max_lt_iff.mpr ⟨by linarith [norm_nonneg (f u-f x)],
      max_lt_iff.mpr ⟨by linarith [norm_nonneg (u-x)],hsmall⟩⟩
  exact hball hq (mem_innerProductLimitingSubdifferentialAt_iff_mem_closure.mp hv)
/-- A noncritical point satisfies the KL inequality with a positive linear desingularizer. -/
theorem hasKLAt_of_not_mem_innerProductLimitingSubdifferentialAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {x : E}
    (hx : (0 : E) ∉ innerProductLimitingSubdifferentialAt f x) :
    HasKLAt f (fun u => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt f u)) x := by
  obtain ⟨c,hc,hbound⟩ := exists_pos_le_infEDist_innerProductLimitingSubdifferentialAt hx
  refine ⟨c/2,half_pos hc,Metric.ball x (c/2),Metric.ball_mem_nhds x (half_pos hc),
    fun t => c⁻¹*t,IsKLDesingularizer.linear (inv_pos.mpr hc) _,?_⟩
  intro u hu
  have hd : ‖u-x‖ < c/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hu.1
  have hf : ‖f u-f x‖ < c/2 := by
    rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hu.2.1)]
    linarith [hu.2.2]
  have hs := hbound u (by linarith)
  rw [deriv_const_mul_id]
  calc
    1 = ENNReal.ofReal c⁻¹*ENNReal.ofReal c := by
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),inv_mul_cancel₀ hc.ne',ENNReal.ofReal_one]
    _ ≤ _ := mul_le_mul' le_rfl hs
