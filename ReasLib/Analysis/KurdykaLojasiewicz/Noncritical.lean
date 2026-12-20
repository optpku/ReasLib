/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.ClosedGraph
public import ReasLib.Analysis.KurdykaLojasiewicz.Basic
public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
public import ReasLib.Analysis.Convex.ProperFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The Kurdyka–Łojasiewicz inequality at noncritical points

When zero is outside the limiting subdifferential, the closed graph in
point, value and subgradient coordinates gives a positive lower bound on
the slope for nearby points with nearby objective values. The reciprocal
of that bound scales a linear desingularizer for a real-valued objective.

For a proper lower semicontinuous Euclidean objective allowed to take
`⊤`, the module proves the pointwise inequality at noncritical points in
the domain of the limiting subdifferential.
-/

@[expose] public section

section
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

namespace KurdykaLojasiewicz

/-- A proper lower semicontinuous objective has the
Kurdyka–Łojasiewicz property at every noncritical point of its limiting subdifferential domain. -/
theorem at_of_noncritical {d : ℕ}
    (σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hDomain : (Subdifferential.limitingOnDomain σ x₀).Nonempty)
    (hNoncritical : 0 ∉ Subdifferential.limitingOnDomain σ x₀) : At σ x₀ := by
  -- Transfer noncriticality to the lifted objective and separate its graph from zero.
  obtain ⟨v, hv⟩ := hDomain
  have hFinite := (Subdifferential.mem_limitingOnDomain_iff.mp hv).1
  rw [Subdifferential.limitingOnDomain_eq_limiting hFinite] at hNoncritical
  obtain ⟨U, hU, V, hV, r, hr, hbound⟩ :=
    Subdifferential.exists_uniform_norm_bound_of_not_mem_limiting hNoncritical
  let g : EuclideanSpace ℝ (Fin d) → EReal := WithBot.some ∘ σ
  have hBot : g x₀ ≠ ⊥ := WithBot.coe_ne_bot
  have hTop : g x₀ < ⊤ := WithBot.coe_lt_coe.mpr hFinite
  have hbase := EReal.coe_toReal hTop.ne hBot
  -- Pull back the value neighborhood to obtain a positive window of real gaps.
  have hVreal : (fun t : ℝ ↦ (t : EReal)) ⁻¹' V ∈ 𝓝 (g x₀).toReal := by
    apply continuous_coe_real_ereal.continuousAt
    rwa [hbase]
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.mp hVreal
  refine at_iff_exists.mpr ⟨fun s ↦ r⁻¹ * s, hBot, hTop, (η : EReal), U,
    EReal.coe_lt_coe_iff.mpr hη, hU, IsDesingularizingOn.linear_coe (inv_pos.mpr hr), ?_⟩
  intro y hy hyBot hyTop s hs hsη
  have hyreal : ((g y).toReal : EReal) = g y := EReal.coe_toReal hyTop.ne hyBot
  have hyV : g y ∈ V := by
    rw [← hyreal]
    apply hηV
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hs]
    exact EReal.coe_lt_coe_iff.mp hsη
  -- The linear slope is the reciprocal of the lower bound on subgradient norms.
  have hdist : ENNReal.ofReal r ≤ Metric.infEDist 0 (Subdifferential.limiting g y) := by
    refine Metric.le_infEDist.mpr fun w hw ↦ ?_
    rw [edist_dist, dist_zero_left]
    exact ENNReal.ofReal_le_ofReal (hbound y hy hyV w hw)
  rw [deriv_const_mul_id]
  calc
    1 = ENNReal.ofReal r⁻¹ * ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal r⁻¹ * Metric.infEDist 0 (Subdifferential.limiting g y) :=
      mul_le_mul_right hdist _

end KurdykaLojasiewicz

end
