/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Closed epigraphs for perturbed constraints

Adding the indicator of a perturbed feasible set to an extended-real objective
gives a joint epigraph in the parameter, decision, and height variables. This
epigraph is closed when the objective is lower semicontinuous and avoids
`⊥`, the inequality functions are lower semicontinuous, and the equality
functions are affine. A coordinate cutoff distinguishes inequalities from
equalities.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 29.
-/

public section

namespace Bifunction

/-- The objective plus the indicator of the perturbed feasible set has a closed
joint real-height epigraph when the objective and inequality constraints are lower
semicontinuous, the objective avoids `⊥`, and the equality constraints are affine.
The cutoff separates the coordinates with bounds `g i x ≤ u i` from those with
equalities `g i x = u i`. -/
theorem isClosed_realEpigraph_of_closedConstraints {m n : ℕ}
    (f : (Fin n → ℝ) → EReal) (g : Fin m → (Fin n → ℝ) → ℝ) (cutoff : ℕ)
    (hf : LowerSemicontinuous f) (hf_ne_bot : ∀ x, f x ≠ ⊥)
    (hg : ∀ i : Fin m, (i : ℕ) < cutoff →
      LowerSemicontinuous (fun x => (g i x : EReal)))
    (haff : ∀ i : Fin m, cutoff ≤ (i : ℕ) →
      ∃ a : AffineMap ℝ (Fin n → ℝ) ℝ, ∀ x, a x = g i x) :
    IsClosed (realEpigraph (Function.uncurry fun (u : Fin m → ℝ) x =>
      f x + extendedIndicator
        {y | ∀ i : Fin m, if (i : ℕ) < cutoff then g i y ≤ u i else g i y = u i} x)) := by
  let objectiveEpigraph : Set (((Fin m → ℝ) × (Fin n → ℝ)) × ℝ) :=
    {p | f p.1.2 ≤ (p.2 : EReal)}
  let feasibleGraph : Set (((Fin m → ℝ) × (Fin n → ℝ)) × ℝ) :=
    ⋂ i : Fin m, {p |
      if (i : ℕ) < cutoff then g i p.1.2 ≤ p.1.1 i else g i p.1.2 = p.1.1 i}
  have hx : Continuous fun p : ((Fin m → ℝ) × (Fin n → ℝ)) × ℝ => p.1.2 :=
    continuous_snd.comp continuous_fst
  have hObjective : IsClosed objectiveEpigraph :=
    hf.isClosed_real_epigraph.preimage (hx.prodMk continuous_snd)
  have hFeasible : IsClosed feasibleGraph := by
    refine isClosed_iInter fun i => ?_
    have hu : Continuous fun p : ((Fin m → ℝ) × (Fin n → ℝ)) × ℝ => p.1.1 i :=
      (continuous_apply i).comp (continuous_fst.comp continuous_fst)
    by_cases hi : (i : ℕ) < cutoff
    · have hClosed := (hg i hi).isClosed_real_epigraph.preimage (hx.prodMk hu)
      simpa [hi, realEpigraph, Set.preimage] using hClosed
    · obtain ⟨a, ha⟩ := haff i (le_of_not_gt hi)
      simpa [hi, ha] using isClosed_eq (a.continuous_of_finiteDimensional.comp hx) hu
  have hEpigraph :
      realEpigraph (Function.uncurry fun (u : Fin m → ℝ) x =>
        f x + extendedIndicator
          {y | ∀ i : Fin m, if (i : ℕ) < cutoff then g i y ≤ u i else g i y = u i} x) =
        objectiveEpigraph ∩ feasibleGraph := by
    ext p
    let S : Set (Fin n → ℝ) :=
      {y | ∀ i : Fin m, if (i : ℕ) < cutoff then g i y ≤ p.1.1 i else g i y = p.1.1 i}
    change f p.1.2 + extendedIndicator S p.1.2 ≤ (p.2 : EReal) ↔
      f p.1.2 ≤ (p.2 : EReal) ∧ p ∈ feasibleGraph
    have hmem : p ∈ feasibleGraph ↔ p.1.2 ∈ S := Set.mem_iInter
    rw [hmem]
    by_cases hp : p.1.2 ∈ S
    · rw [extendedIndicator_of_mem hp, add_zero]
      simp [hp]
    · rw [extendedIndicator_of_not_mem hp, EReal.add_top_of_ne_bot (hf_ne_bot p.1.2)]
      simp [hp, not_le_of_gt (EReal.coe_lt_top p.2)]
  rw [hEpigraph]
  exact hObjective.inter hFeasible

end Bifunction
