module

public import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
public import ReasLib.Topology.MetricSpace.Projection

universe u

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- Two best approximations to a point from a convex subset of a real inner product space coincide. -/
private theorem eq_of_isBestApproximation_of_convex {C : Set 𝓗} (hC_convex : Convex ℝ C)
    {x p q : 𝓗} (hp : IsBestApproximation x C p) (hq : IsBestApproximation x C q) : p = q := by
  by_contra hpq
  have hnorm : ‖x - p‖ = ‖x - q‖ := by
    simpa only [dist_eq_norm] using hp.2.trans hq.2.symm
  have hne : x - p ≠ x - q := by
    intro heq
    apply hpq
    simpa only [sub_sub_cancel] using congrArg (fun z : 𝓗 => x - z) heq
  have hmid : x - midpoint ℝ p q = (1 / 2 : ℝ) • ((x - p) + (x - q)) := by
    change x -ᵥ midpoint ℝ p q = (1 / 2 : ℝ) • ((x -ᵥ p) + (x -ᵥ q))
    rw [vsub_midpoint, ← smul_add, invOf_eq_inv, one_div]
  have hcloser : dist x (midpoint ℝ p q) < dist x p := by
    rw [dist_eq_norm, dist_eq_norm, hmid]
    exact (norm_midpoint_lt_iff hnorm).mpr hne
  have hlower : Metric.infDist x C ≤ dist x (midpoint ℝ p q) :=
    Metric.infDist_le_dist_of_mem (hC_convex.midpoint_mem hp.1 hq.1)
  exact (not_lt_of_ge hlower) (hcloser.trans_eq hp.2)

/-- Every nonempty closed convex subset of a complete real inner product space is Chebyshev:
each point has a unique best approximation in the set. -/
public theorem isChebyshev_of_nonempty_isClosed_convex [CompleteSpace 𝓗] {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    IsChebyshev C := by
  intro x
  obtain ⟨p, hpC, hpmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hC_nonempty hC_closed.isComplete hC_convex x
  have hp : IsBestApproximation x C p := by
    refine ⟨hpC, ?_⟩
    rw [Metric.infDist_eq_iInf]
    simpa only [dist_eq_norm] using hpmin
  exact ⟨p, hp, fun q hq => eq_of_isBestApproximation_of_convex hC_convex hq hp⟩

open Filter Bornology

/-- The norm of the projection point is bounded by the distance to the Chebyshev set plus
the norm of the input point. -/
private lemma norm_projectionPoint_le_infDist_add_norm {X : Type u} [NormedAddCommGroup X]
    {C : Set X} (hC : IsChebyshev C) (x : X) :
    ‖projectionPoint C hC x‖ ≤ Metric.infDist x C + ‖x‖ := by
  -- Rewrite the projector as `(P_C x - x) + x` and apply the triangle inequality.
  calc
    ‖projectionPoint C hC x‖ = ‖(projectionPoint C hC x - x) + x‖ := by
      simp [sub_eq_add_neg, add_assoc]
    _ ≤ ‖projectionPoint C hC x - x‖ + ‖x‖ := norm_add_le _ _
    _ = dist x (projectionPoint C hC x) + ‖x‖ := by
      rw [dist_eq_norm, norm_sub_rev]
    _ = Metric.infDist x C + ‖x‖ := by
      rw [(projectionPoint_isBestApproximation C hC x).2]

/-- When a sequence and its projection points converge, the limit of the projection points
is a best approximation to the limit of the input sequence. -/
private lemma isBestApproximation_of_tendsto_projection_subsequence {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H} (hC : IsChebyshev C)
    {u : ℕ → H} {x y : H} (hu : Tendsto u atTop (nhds x))
    (hy : Tendsto (fun n ↦ projectionPoint C hC (u n)) atTop (nhds y)) :
    y ∈ C ∧ dist x y = Metric.infDist x C := by
  have hclosed : IsClosed C := by
    exact IsChebyshev.isClosed hC
  have hy_mem : y ∈ C := by
    -- Every term of the projection sequence lies in `C`, and `C` is closed.
    exact hclosed.mem_of_tendsto hy (Filter.Eventually.of_forall fun n =>
      projectionPoint_mem C hC (u n))
  have hdist_proj :
      Tendsto (fun n ↦ dist (u n) (projectionPoint C hC (u n))) atTop (nhds (dist x y)) := by
    -- Distance is continuous in both variables, so it passes to the joint limit.
    exact (continuous_fst.dist continuous_snd).tendsto (x, y) |>.comp (hu.prodMk_nhds hy)
  have hinfDist :
      Tendsto (fun n ↦ Metric.infDist (u n) C) atTop (nhds (Metric.infDist x C)) := by
    -- The distance-to-set function is continuous.
    exact (Metric.continuous_infDist_pt C).tendsto x |>.comp hu
  have hdist_inf :
      Tendsto (fun n ↦ dist (u n) (projectionPoint C hC (u n))) atTop
        (nhds (Metric.infDist x C)) := by
    -- Each term realizes the distance to `C`.
    exact Tendsto.congr' (Filter.Eventually.of_forall fun n =>
      ((projectionPoint_isBestApproximation C hC (u n)).2).symm) hinfDist
  exact ⟨hy_mem, tendsto_nhds_unique hdist_proj hdist_inf⟩

/-- In a finite-dimensional real inner product space, the map sending each point to its
unique best approximation in a Chebyshev set is continuous. -/
public theorem IsChebyshev.continuous_projectionPoint [FiniteDimensional ℝ 𝓗] {C : Set 𝓗} (hC : IsChebyshev C) :
    Continuous (projectionPoint C hC) := by
  -- Use sequential compactness of bounded sequences of projection points.
  refine (continuous_iff_seqContinuous).2 ?_
  intro u x hu
  -- It suffices to show that every subsequence of the projection sequence has a further
  -- subsubsequence converging to the desired limit.
  refine tendsto_of_subseq_tendsto ?_
  intro ns hns
  have hu_sub : Tendsto (fun n ↦ u (ns n)) atTop (nhds x) := hu.comp hns
  have hu_bdd : IsBounded (Set.range fun n ↦ u (ns n)) :=
    Metric.isBounded_range_of_tendsto _ hu_sub
  have hd_bdd : IsBounded (Set.range fun n ↦ Metric.infDist (u (ns n)) C) :=
    Metric.isBounded_range_of_tendsto _ <|
      ((Metric.continuous_infDist_pt C).tendsto x).comp hu_sub
  obtain ⟨Ru, _, hRu⟩ := hu_bdd.subset_closedBall_lt 0 (0 : 𝓗)
  obtain ⟨Rd, _, hRd⟩ := hd_bdd.subset_closedBall_lt 0 (0 : ℝ)
  let R : ℝ := Rd + Ru
  have hproj_mem :
      ∀ n, projectionPoint C hC (u (ns n)) ∈ Metric.closedBall (0 : 𝓗) R := by
    intro n
    have hu_mem : u (ns n) ∈ Metric.closedBall (0 : 𝓗) Ru := hRu ⟨n, rfl⟩
    have hu_norm : ‖u (ns n)‖ ≤ Ru := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hu_mem
    have hd_mem : Metric.infDist (u (ns n)) C ∈ Metric.closedBall (0 : ℝ) Rd := hRd ⟨n, rfl⟩
    have hd_le : Metric.infDist (u (ns n)) C ≤ Rd := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg Metric.infDist_nonneg] using hd_mem
    have hproj_norm :
        ‖projectionPoint C hC (u (ns n))‖ ≤ R := by
      calc
        ‖projectionPoint C hC (u (ns n))‖
            ≤ Metric.infDist (u (ns n)) C + ‖u (ns n)‖ :=
          norm_projectionPoint_le_infDist_add_norm hC (u (ns n))
        _ ≤ Rd + Ru := add_le_add hd_le hu_norm
        _ = R := rfl
    simpa only [Metric.mem_closedBall, dist_zero_right] using hproj_norm
  obtain ⟨y, _hy_closure, φ, hφmono, hφtendsto⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hproj_mem
  have hu_subsub : Tendsto (fun n ↦ u (ns (φ n))) atTop (nhds x) :=
    hu_sub.comp hφmono.tendsto_atTop
  have hy_best :
      y ∈ C ∧ dist x y = Metric.infDist x C := by
    -- The subsubsequence limit remains a best approximation of `x`.
    simpa [Function.comp_def] using
      isBestApproximation_of_tendsto_projection_subsequence hC hu_subsub hφtendsto
  have hy_eq : y = projectionPoint C hC x :=
    eq_projectionPoint_of_isBestApproximation C hC hy_best
  refine ⟨φ, ?_⟩
  -- Uniqueness of the best approximation identifies every cluster point with `P_C x`.
  simpa [Function.comp_def, hy_eq] using hφtendsto

/-- In a finite-dimensional real inner product space, projection onto a Chebyshev set is
continuous when the set is equipped with its subtype topology. -/
public theorem IsChebyshev.continuous_chebyshevProjector [FiniteDimensional ℝ 𝓗] {C : Set 𝓗} (hC : IsChebyshev C) :
    Continuous (chebyshevProjector C hC) := by
  -- First prove continuity of the ambient projection point map.
  have hcont : Continuous (projectionPoint C hC) :=
    hC.continuous_projectionPoint
  -- Then package the continuous ambient map into the subtype-valued projector.
  change Continuous (fun x : 𝓗 => (⟨projectionPoint C hC x, projectionPoint_mem C hC x⟩ : C))
  exact hcont.subtype_mk (projectionPoint_mem C hC)
