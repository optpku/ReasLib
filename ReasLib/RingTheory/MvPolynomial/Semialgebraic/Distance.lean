/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Extremum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Sum

/-!
# Squared distance to a semialgebraic set

The squared Euclidean distance to a nonempty semialgebraic set is semialgebraic
as a function of the point's coordinates. The squared distance between two points
is the polynomial sum of squared coordinate differences. Taking its infimum over
the second point gives the squared distance to the set, including when the
infimum is approached but never attained.
-/

public section

open scoped BigOperators

/-- Squared distance from a point to a nonempty set satisfies the
lower-cut conditions for the squared point-to-point distances. -/
private lemma sqInfDistCut {E : Type*} [MetricSpace E] (x : E) {S : Set E} (hS : S.Nonempty) :
    (∀ y ∈ S, ¬ dist x y ^ 2 < Metric.infDist x S ^ 2) ∧
      ∀ b, Metric.infDist x S ^ 2 < b → ∃ y ∈ S, dist x y ^ 2 < b := by
  -- The lower bound follows by squaring; approximate the distance within `√b`.
  refine ⟨fun y hy ↦ not_lt_of_ge ((sq_le_sq₀ Metric.infDist_nonneg dist_nonneg).mpr
    (Metric.infDist_le_dist_of_mem hy)), fun b hb ↦ ?_⟩
  have hb0 : 0 ≤ b := (sq_nonneg _).trans hb.le
  have hlt : Metric.infDist x S < Real.sqrt b := by
    apply (sq_lt_sq₀ Metric.infDist_nonneg (Real.sqrt_nonneg b)).mp
    rwa [Real.sq_sqrt hb0]
  obtain ⟨y, hy, hylt⟩ := (Metric.infDist_lt_iff hS).mp hlt
  refine ⟨y, hy, ?_⟩
  have hsq := (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg b)).mpr hylt
  rwa [Real.sq_sqrt hb0] at hsq

/-- The polynomial sum of squared coordinate differences evaluates
to squared Euclidean distance. -/
private lemma euclideanSqDistEval {i : Type*} [Fintype i] (x y : i → ℝ) :
    MvPolynomial.eval (Sum.elim x y)
      (∑ j, (MvPolynomial.X (.inl j) - MvPolynomial.X (.inr j)) ^ 2) =
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ i) (WithLp.toLp 2 y) ^ 2 := by
  -- Expand the Euclidean squared distance coordinatewise.
  simp only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, map_sum, map_pow,
    MvPolynomial.eval_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]

/-- The squared Euclidean distance to a nonempty semialgebraic set is
semialgebraic in Euclidean coordinates. -/
theorem Function.isSemialgebraic_sqInfDist {dim : ℕ} (region : Set (EuclideanSpace ℝ (Fin dim)))
    (hNonempty : region.Nonempty) (hRegion : (WithLp.toLp 2 ⁻¹' region).isSemialgebraic) :
    Function.isSemialgebraic (fun point : Fin dim → ℝ ↦
      ((Metric.infDist (WithLp.toLp 2 point) region ^ 2 : ℝ) : WithTop ℝ)) := by
  let p : MvPolynomial (Sum (Fin dim) (Fin dim)) ℝ :=
    ∑ j, (MvPolynomial.X (.inl j) - MvPolynomial.X (.inr j)) ^ 2
  let cost (x : Sum (Fin dim) (Fin dim) → ℝ) : WithTop ℝ := MvPolynomial.eval x p
  let params := WithLp.toLp 2 ⁻¹' region
  have hCost (x y : Fin dim → ℝ) :
      cost (Sum.elim x y) =
        (dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin dim)) (WithLp.toLp 2 y) ^ 2 : ℝ) :=
    congrArg WithTop.some (euclideanSqDistEval x y)
  -- The squared cost has a uniform lower bound of zero in each fiber.
  have hLower (x : Fin dim → ℝ) :
      BddBelow ((fun y ↦ cost (Sum.elim x y)) '' params) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    change 0 ≤ cost (Sum.elim x y)
    rw [hCost, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact sq_nonneg _
  have hSem := Function.isSemialgebraic_sInf cost params
    (Function.isSemialgebraic_eval p) hRegion hLower
  have hEq (x : Fin dim → ℝ) :
      sInf ((fun y ↦ cost (Sum.elim x y)) '' params) =
        ((Metric.infDist (WithLp.toLp 2 x) region ^ 2 : ℝ) : WithTop ℝ) := by
    let a : EuclideanSpace ℝ (Fin dim) := WithLp.toLp 2 x
    obtain ⟨hBound, hApprox⟩ := sqInfDistCut a hNonempty
    refine (WithTop.isGLB_sInf' (hLower x)).unique ⟨?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      change _ ≤ cost (Sum.elim x y)
      rw [hCost, WithTop.coe_le_coe]
      exact le_of_not_gt (hBound (WithLp.toLp 2 y) hy)
    · intro z hz
      refine le_of_not_gt fun hlt ↦ ?_
      cases z using WithTop.recTopCoe with
      | top =>
        obtain ⟨y, hy⟩ := hNonempty
        have hMem : WithLp.ofLp y ∈ params := by
          simpa only [params, Set.mem_preimage, WithLp.toLp_ofLp] using hy
        have hz' := hz (Set.mem_image_of_mem (fun y ↦ cost (Sum.elim x y)) hMem)
        change (⊤ : WithTop ℝ) ≤ cost (Sum.elim x (WithLp.ofLp y)) at hz'
        rw [hCost] at hz'
        exact WithTop.not_top_le_coe _ hz'
      | coe b =>
        obtain ⟨y, hy, hDist⟩ := hApprox b (WithTop.coe_lt_coe.mp hlt)
        have hMem : WithLp.ofLp y ∈ params := by
          simpa only [params, Set.mem_preimage, WithLp.toLp_ofLp] using hy
        have hz' := hz (Set.mem_image_of_mem (fun y ↦ cost (Sum.elim x y)) hMem)
        change (b : WithTop ℝ) ≤ cost (Sum.elim x (WithLp.ofLp y)) at hz'
        rw [hCost, WithLp.toLp_ofLp] at hz'
        exact hDist.not_ge (WithTop.coe_le_coe.mp hz')
  exact (funext hEq) ▸ hSem
