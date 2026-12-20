/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Chengliang Tan, ReasBook
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.DerivativeRoots
public import ReasLib.Topology.MetricSpace.Excess
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Complex.Module
import ReasLib.Analysis.Polynomial.Sendov
import ReasLib.Analysis.Polynomial.WeightedDerivative
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-derivative Sendov bound

For a complex polynomial with all zeros in the closed unit disk, this module
bounds the distance from each zero to a zero of the iterated derivative. It also
bounds the directed excess from the original root set to the derivative root set
and to its real convex hull.
-/

public section

namespace Polynomial

private lemma iterate_roots_in_disk {q : ℂ[X]}
    (hq : q.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (k : ℕ) (hk : k ≤ q.natDegree) :
    (derivative^[k] q).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
  induction k with
  | zero => simpa using hq
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hpos : 0 < (derivative^[k] q).degree := natDegree_pos_iff_degree_pos.mp (by
      rw [natDegree_iterate_derivative_eq]
      omega)
    exact (rootSet_derivative_subset_convexHull_rootSet hpos).trans
      (convexHull_min (ih (by omega)) (convex_closedBall (0 : ℂ) 1))

/-- Every prescribed root of a complex polynomial of degree at least two whose zeros lie
in the closed unit disk has a root of its `s`-fold ordinary derivative within distance
`2 * s / (s + 1)`, for `1 ≤ s < p.natDegree`. -/
theorem existsRootNearIterateDerivative (p : ℂ[X]) (s : ℕ)
    (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree) (a : ℂ) (ha : p.IsRoot a) :
    ∃ ζ : ℂ, (derivative^[s] p).IsRoot ζ ∧
      ‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) := by
  have hp := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  have ha' : a ∈ p.rootSet ℂ := by
    simpa only [mem_rootSet_of_ne hp, coe_aeval_eq_eval, IsRoot] using ha
  by_cases hsone : s = 1
  · subst s
    obtain ⟨ζ, hζ, hd⟩ := Polynomial.sendov hdegree rfl (fun w hw => by
      have hw' : w ∈ p.rootSet ℂ := by
        simpa only [mem_rootSet_of_ne hp, coe_aeval_eq_eval, IsRoot] using (mem_roots hp).mp hw
      simpa only [Metric.mem_closedBall, dist_zero_right] using hroots hw') ha
    refine ⟨ζ, by simpa only [Function.iterate_one, IsRoot] using hζ, ?_⟩
    rw [norm_sub_rev]
    norm_num
    exact hd
  · obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr ha
    have hq : q ≠ 0 := by
      rintro rfl
      exact hp (hpq.trans (mul_zero _))
    have hdegreeq : p.natDegree = 1 + q.natDegree := by
      conv_lhs => rw [hpq, natDegree_mul (X_sub_C_ne_zero a) hq, natDegree_X_sub_C]
    have hqroots : q.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro w hw
      apply hroots
      apply (mem_rootSet_of_ne hp).mpr
      have hw' : q.eval w = 0 := by
        simpa only [coe_aeval_eq_eval] using (mem_rootSet_of_ne hq).mp hw
      rw [coe_aeval_eq_eval, hpq, eval_mul, hw', mul_zero]
    let g := derivative^[s - 1] q
    have hg : 0 < g.natDegree := by
      change 0 < (derivative^[s - 1] q).natDegree
      rw [natDegree_iterate_derivative_eq]
      omega
    have hder : derivative^[s] q = g.derivative := by
      calc
        derivative^[s] q = derivative^[(s - 1) + 1] q := by rw [Nat.sub_add_cancel hs]
        _ = g.derivative := Function.iterate_succ_apply' derivative (s - 1) q
    have hid : derivative^[s] p = weightedDerivative s g a := by
      rw [weightedDerivative, hpq, sub_mul, mul_comm X q, iterate_derivative_sub,
        iterate_derivative_mul_X, iterate_derivative_C_mul, hder, nsmul_eq_mul, C_eq_natCast]
      change g.derivative * X + (s : ℂ[X]) * g - C a * g.derivative = _
      ring
    have hgroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 :=
      iterate_roots_in_disk hqroots (s - 1) (by omega)
    obtain ⟨ζ, hζ, hd⟩ := existsRootNearDerivativeCombination s g.natDegree g a
      (by omega) hg rfl (by
        intro z hz
        have hz' := hgroots hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz'
        rw [Metric.mem_closedBall,
          @dist_eq_norm ℂ (@NormedAddCommGroup.toSeminormedAddCommGroup ℂ
            Complex.instNormedAddCommGroup)]
        exact hz')
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hroots ha')
    refine ⟨ζ, ?_, hd⟩
    rw [hid]
    exact hζ

/-- For a complex polynomial of degree at least two whose zeros lie in the closed unit
disk, the directed distance from its distinct zeros to those of its `s`-fold ordinary
derivative is at most `2 * s / (s + 1)`, for `1 ≤ s < p.natDegree`. -/
theorem rootExcess_le (p : ℂ[X]) (s : ℕ) (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree) :
    Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) ≤
      2 * (s : ℝ) / ((s : ℝ) + 1) := by
  apply Metric.excess_le_of_witness (by positivity)
  intro a ha
  have hp := ne_zero_of_mem_rootSet ha
  have ha' : p.IsRoot a := by
    simpa only [mem_rootSet_of_ne hp, coe_aeval_eq_eval, IsRoot] using ha
  obtain ⟨ζ, hζ, hd⟩ := existsRootNearIterateDerivative p s hdegree hroots hs hsdegree a ha'
  have hder : derivative^[s] p ≠ 0 :=
    ne_zero_of_natDegree_gt (show 0 < (derivative^[s] p).natDegree by
      rw [natDegree_iterate_derivative_eq]
      omega)
  exact ⟨ζ, by simpa only [mem_rootSet_of_ne hder, coe_aeval_eq_eval, IsRoot] using hζ,
    by simpa only [dist_eq_norm] using hd⟩

/-- For a complex polynomial of degree at least two whose zeros lie in the closed unit
disk, the directed distance from its distinct zeros to the real convex hull of the
distinct zeros of its `s`-fold ordinary derivative is at most `2 * s / (s + 1)`,
for `1 ≤ s < p.natDegree`. -/
theorem rootConvexHullExcess_le (p : ℂ[X]) (s : ℕ) (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree) :
    Metric.excess (p.rootSet ℂ) (convexHull ℝ ((derivative^[s] p).rootSet ℂ)) ≤
      2 * (s : ℝ) / ((s : ℝ) + 1) := by
  let F := ((derivative^[s] p).rootSet ℂ)
  have hupper := Polynomial.rootExcess_le p s hdegree hroots hs hsdegree
  change Metric.excess (p.rootSet ℂ) F ≤ _ at hupper
  change Metric.excess (p.rootSet ℂ) (convexHull ℝ F) ≤ _
  rcases Set.eq_empty_or_nonempty F with hF | hF
  · simpa [hF] using hupper
  by_cases hE : (p.rootSet ℂ).Nonempty
  · apply csSup_le (hE.image _)
    rintro _ ⟨a, ha, rfl⟩
    exact (Metric.infDist_le_infDist_of_subset (subset_convexHull ℝ F) hF).trans
      ((le_csSup ((p.rootSet_finite ℂ).image _).bddAbove
        (Set.mem_image_of_mem (fun z => Metric.infDist z F) ha)).trans hupper)
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simp [Metric.excess]
    positivity

end Polynomial
