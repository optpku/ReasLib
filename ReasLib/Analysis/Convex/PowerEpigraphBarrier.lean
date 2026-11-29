module

public import ReasLib.Analysis.Convex.SelfConcordance.EpigraphBarrier
public import ReasLib.Analysis.Convex.SelfConcordance.SublevelBarrier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

noncomputable section

/-- The planar power epigraph barrier is a total real-valued function for every real `p`.
It sums the zero-threshold logarithmic sublevel barriers of the constraint maps
`(x, t) ↦ -t` and `(x, t) ↦ x^2 - t^(2 / p)`. -/
@[expose] def separableLogBarrierF4 (p : ℝ) : ℝ × ℝ → ℝ :=
  sublevelLogBarrier (fun q : ℝ × ℝ ↦ -q.2) 0 +
    sublevelLogBarrier (fun q : ℝ × ℝ ↦ q.1 ^ (2 : ℕ) - Real.rpow q.2 (2 / p)) 0

/-- At every real pair `(x, t)`, the two logarithmic sublevel factors evaluate to
`-log t` and `-log (t^(2 / p) - x^2)`, respectively. -/
theorem separableLogBarrierF4_apply (p x t : ℝ) :
    separableLogBarrierF4 p (x, t) =
      -Real.log t - Real.log (Real.rpow t (2 / p) - x ^ (2 : ℕ)) := by
  simp [separableLogBarrierF4, sublevelLogBarrier, sub_eq_add_neg, add_comm]

/-- Both logarithmic arguments of the planar power epigraph barrier are positive exactly
when `t > 0` and `(y, t^(2 / p))` lies in the strict epigraph of the square function. -/
theorem powerEpigraphBarrier_domain_iff (p y t : ℝ) :
    0 < t ∧ 0 < Real.rpow t (2 / p) - y ^ (2 : ℕ) ↔
      0 < t ∧
        (y, Real.rpow t (2 / p)) ∈
          ConvexAnalysis.strictConstrainedEpigraph Set.univ (fun x : ℝ ↦ x ^ (2 : ℕ)) := by
  rw [ConvexAnalysis.mem_strictConstrainedEpigraph_iff]
  simp only [Set.mem_univ, true_and, sub_pos]
