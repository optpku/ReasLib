/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ImageReduction
public import ReasLib.Analysis.Matrix.Convergence
public import ReasLib.Optimization.Problems.ADMM.SubgradientGraph
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Ring

/-!
# Transporting reduced ADMM limits

Convergence of the constraint images and of the scaled multiplier to a reduced KKT
triple, together with convergence of the reduced objective values, gives vanishing
primal residual and second-image increments. The original objective divided by the
penalty tends to the similarly scaled optimal value, and multiplying the reduced
limit multiplier by the penalty gives an optimal multiplier for the original problem.

When both constraint maps are injective, compatible primal preimages satisfy the
original KKT conditions by closedness of the subgradient graphs.
-/

public section

open Filter

namespace ADMM.ConvergenceProof

/-- With injective primal maps, compatible image limits yield the original KKT
triple through closedness of the original subgradient graphs. -/
lemma original_kkt_of_limits {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    {β γ : ℝ} (hβ : 0 < β) (z : Trajectory P β γ)
    {q v u : Fin m → ℝ} (hfeas : q + v = 0)
    (hq : Tendsto (fun k ↦ P.A.mulVec (z.x k)) atTop (nhds q))
    (hv : Tendsto (fun k ↦ P.B.mulVec (z.y k) - P.b) atTop (nhds v))
    (hu : Tendsto (fun k ↦ β⁻¹ • z.multiplier k) atTop (nhds u))
    (hA : Function.Injective P.A.mulVec) (hB : Function.Injective P.B.mulVec)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (hx : P.A.mulVec x = q) (hy : P.B.mulVec y - P.b = v) :
    P.IsKKT x y (β • u) := by
  have hxs : Tendsto (fun k ↦ z.x (k + 1)) atTop (nhds x) :=
    (Matrix.tendsto_of_mulVec_tendsto P.A hA (by rwa [hx])).comp (tendsto_add_atTop_nat 1)
  have hys : Tendsto (fun k ↦ z.y (k + 1)) atTop (nhds y) := by
    apply (Matrix.tendsto_of_mulVec_tendsto P.B hB ?_).comp (tendsto_add_atTop_nat 1)
    have h := hv.add_const P.b
    simpa only [← hy, sub_add_cancel] using h
  have hum : Tendsto z.multiplier atTop (nhds (β • u)) := by
    simpa only [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul] using hu.const_smul β
  have hqs := hq.comp (tendsto_add_atTop_nat 1)
  have hvs := hv.comp (tendsto_add_atTop_nat 1)
  have hAc : Continuous (fun a : Fin m → ℝ ↦ P.A.transpose.mulVec a) :=
    continuous_const.matrix_mulVec continuous_id
  have hBc : Continuous (fun a : Fin m → ℝ ↦ P.B.transpose.mulVec a) :=
    continuous_const.matrix_mulVec continuous_id
  have hnormalF := hAc.continuousAt.tendsto.comp (hum.add ((hqs.add hv).const_smul β))
  have hnormalG := hBc.continuousAt.tendsto.comp (hum.add ((hqs.add hvs).const_smul β))
  have hfirst := subgradient_of_tendsto hf (fun k ↦ (Trajectory.original_graph_laws P hf hg hβ z k).1)
    hxs (by simpa only [Function.comp_apply, hfeas, smul_zero, add_zero] using hnormalF.neg)
  have hsecond := subgradient_of_tendsto hg (fun k ↦ (Trajectory.original_graph_laws P hf hg hβ z k).2)
    hys (by simpa only [Function.comp_apply, hfeas, smul_zero, add_zero] using hnormalG.neg)
  refine ⟨hfirst, hsecond, ?_⟩
  have h : P.A.mulVec x + (P.B.mulVec y - P.b) = 0 := by rw [hx, hy, hfeas]
  exact sub_eq_zero.mp (by simpa only [← add_sub_assoc] using h)

/-- A convergent reduced orbit with a reduced KKT limit and convergent reduced
objective values gives vanishing original residual and second-image increment,
convergence of the scaled original objective, and an optimal original multiplier.
If both primal maps are injective, any compatible preimages form an original
KKT triple with the scaled limit multiplier. -/
theorem reducedOrbitConclusions_from_limits {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ)
    {q v u : Fin m → ℝ}
    (hq : Tendsto (fun k ↦ P.A.mulVec (z.x k)) atTop (nhds q))
    (hv : Tendsto (fun k ↦ P.B.mulVec (z.y k) - P.b) atTop (nhds v))
    (hu : Tendsto (fun k ↦ β⁻¹ • z.multiplier k) atTop (nhds u))
    (hred : (P.reduced β).IsKKT q v u)
    (hF : Tendsto (fun k ↦ (P.reduced β).f (P.A.mulVec (z.x k))) atTop
      (nhds ((P.reduced β).f q)))
    (hG : Tendsto (fun k ↦ (P.reduced β).g (P.B.mulVec (z.y k) - P.b)) atTop
      (nhds ((P.reduced β).g v))) :
    Tendsto (fun k ↦ P.A.mulVec (z.x k) + (P.B.mulVec (z.y k) - P.b)) atTop (nhds 0) ∧
    Tendsto (fun k ↦ (P.B.mulVec (z.y k) - P.b) -
      (P.B.mulVec (z.y (k - 1)) - P.b)) atTop (nhds 0) ∧
    Tendsto (fun k ↦ P.objective (z.x k) (z.y k) / (β : EReal)) atTop
      (nhds (P.optimalValue / (β : EReal))) ∧
    P.IsOptimalMultiplier (β • u) ∧
    ∀ _ : Function.Injective P.A.mulVec, Function.Injective P.B.mulVec →
      ∀ x y, P.A.mulVec x = q → P.B.mulVec y - P.b = v → P.IsKKT x y (β • u) := by
  have hfeas : q + v = 0 := by
    simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b] using hred.feasible
  have hres : Tendsto (fun k ↦ P.A.mulVec (z.x k) + (P.B.mulVec (z.y k) - P.b))
      atTop (nhds 0) := by simpa only [hfeas] using hq.add hv
  have hinc : Tendsto (fun k ↦ (P.B.mulVec (z.y k) - P.b) -
      (P.B.mulVec (z.y (k - 1)) - P.b)) atTop (nhds 0) := by
    simpa only [sub_self, Function.comp_apply] using hv.sub (hv.comp (tendsto_sub_atTop_nat 1))
  have hopt := Problem.isOptimalMultiplier_of_reduced_isKKT P hf hg hKKT hβ hred
  refine ⟨hres, hinc, ?_, hopt, original_kkt_of_limits P hf hg hβ z hfeas hq hv hu⟩
  obtain ⟨cf, hcf, _⟩ := hred.firstStationary
  obtain ⟨cg, hcg, _⟩ := hred.secondStationary
  have hsum : Tendsto (fun k ↦ (P.reduced β).f (P.A.mulVec (z.x k)) +
      (P.reduced β).g (P.B.mulVec (z.y k) - P.b)) atTop
      (nhds ((P.reduced β).f q + (P.reduced β).g v)) := by
    rw [hcf] at hF
    rw [hcg] at hG
    rw [hcf, hcg]
    exact (EReal.continuousAt_add_coe_coe cf cg).tendsto.comp (hF.prodMk_nhds hG)
  have hsumValue : (P.reduced β).f q + (P.reduced β).g v = P.optimalValue / (β : EReal) := by
    rw [← Problem.objective_apply, ← hred.optimalValue_eq_objective]
    exact Problem.reduced_optimalValue P hf hg hKKT hβ hγ z
  rw [hsumValue] at hsum
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply (hsum.comp (tendsto_add_atTop_nat 1)).congr
  intro k
  have hfirst := (Trajectory.firstImage_values P hf hg hKKT hβ hγ z k).2
  have hsecond := (Trajectory.secondImage_values P hf hg hKKT hβ hγ z k).2
  obtain ⟨a, ha, _⟩ := (Trajectory.original_graph_laws P hf hg hβ z k).1
  obtain ⟨b, hb, _⟩ := (Trajectory.original_graph_laws P hf hg hβ z k).2
  simp only [Function.comp_apply, Problem.reduced_f, Problem.reduced_g,
    ImageReduction.reducedFirst_apply, ImageReduction.reducedSecond_apply,
    hfirst, hsecond, Problem.objective_apply, ha, hb, ← EReal.coe_add, ← EReal.coe_div]
  congr 1
  ring

end ADMM.ConvergenceProof
