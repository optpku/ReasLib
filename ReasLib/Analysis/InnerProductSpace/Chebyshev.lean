/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Sequences
public import ReasLib.Topology.MetricSpace.Projection

/-!
# Chebyshev sets and nearest-point projections

Every nonempty closed convex subset of a real Hilbert space is Chebyshev, so each
point has a unique nearest point in the set. A point of a convex set is a best
approximation exactly when the projection residual has nonpositive inner product
with every displacement from that point into the set.

The projection is constant along the ray from the projected point through the
input and commutes with translation of the set and input. The file also gives
continuity for Chebyshev projections in finite dimensions, a squared-distance
inequality for convex projections, and a limit form of that inequality.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapters 3, 5, and 7.
-/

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

open scoped InnerProductSpace

/-- For a convex subset `C` of a real inner product space, `p` is a best approximation to `x`
exactly when `p ∈ C` and the variational inequality `⟪y - p, x - p⟫_ℝ ≤ 0` holds for every `y ∈ C`. -/
public theorem isBestApproximation_iff_mem_and_inner_sub_right_nonpos {C : Set 𝓗}
    (hC_convex : Convex ℝ C) {x p : 𝓗} :
    IsBestApproximation x C p ↔ p ∈ C ∧ ∀ y ∈ C, ⟪y - p, x - p⟫_ℝ ≤ 0 := by
  rw [isBestApproximation_iff_mem_and_dist_eq_infDist]
  apply and_congr_right
  intro hp
  simp only [Metric.infDist_eq_iInf, dist_eq_norm]
  simpa only [real_inner_comm (x - p)] using
    (norm_eq_iInf_iff_real_inner_le_zero (u := x) hC_convex hp)

/-- For a convex Chebyshev set `C` in a real inner product space, `p` is the projection of `x`
exactly when `p ∈ C` and the variational inequality `⟪y - p, x - p⟫_ℝ ≤ 0` holds for every `y ∈ C`. -/
public theorem eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos {C : Set 𝓗} (hC : IsChebyshev C)
    (hC_convex : Convex ℝ C) {x p : 𝓗} :
    p = projectionPoint C hC x ↔ p ∈ C ∧ ∀ y ∈ C, ⟪y - p, x - p⟫_ℝ ≤ 0 := by
  rw [← isBestApproximation_iff_mem_and_inner_sub_right_nonpos hC_convex]
  exact ⟨fun hp => hp ▸ projectionPoint_isBestApproximation C hC x,
    eq_projectionPoint_of_isBestApproximation C hC⟩

/-- For a nonempty closed convex subset `C` of a complete real inner product space, the projection
of `x` is the unique nearest point realizing `Metric.infDist x C`. A point `p` equals this projection
exactly when `p ∈ C` and the variational inequality `⟪y - p, x - p⟫_ℝ ≤ 0` holds for every `y ∈ C`. -/
public theorem eq_projectionPoint_iff_of_nonempty_isClosed_convex
    [CompleteSpace 𝓗] {C : Set 𝓗} (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) {x p : 𝓗} :
    p =
        projectionPoint C
          (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) x ↔
      p ∈ C ∧ ∀ y ∈ C, ⟪y - p, x - p⟫_ℝ ≤ 0 := by
  exact eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos
    (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) hC_convex

-- Proof sketch: let `p := projectionPoint C hC x`. To show that the projection of
-- `p + t • (x - p)` is still `p`, it is enough to verify that `p` is again a best approximation
-- for the new point. Use the variational characterization of nearest points on convex Chebyshev
-- sets: the defining inequality for `p = projectionPoint C hC x` scales by the nonnegative factor
-- `t`, so `p` also satisfies the characterization at `p + t • (x - p)`.
/-- For a convex Chebyshev set, the projection of every point on the ray starting at
`projectionPoint C hC x` and pointing toward `x` remains `projectionPoint C hC x`. -/
public theorem projectionPoint_ray_fixed (C : Set 𝓗) (hC : IsChebyshev C) (hC_convex : Convex ℝ C)
    (x : 𝓗) {t : ℝ} (ht : 0 ≤ t) :
    projectionPoint C hC (projectionPoint C hC x + t • (x - projectionPoint C hC x)) =
      projectionPoint C hC x := by
  -- Read off the projection variational inequality at the original point `x`.
  have hx :
      projectionPoint C hC x ∈ C ∧
        ∀ y ∈ C, ⟪y - projectionPoint C hC x, x - projectionPoint C hC x⟫_ℝ ≤ 0 := by
    exact
      (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hC hC_convex).mp rfl
  -- Apply the same characterization at the point on the residual ray.
  have hray :
      projectionPoint C hC x =
        projectionPoint C hC (projectionPoint C hC x + t • (x - projectionPoint C hC x)) := by
    refine
      (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hC hC_convex).mpr ?_
    refine ⟨hx.1, ?_⟩
    intro y hy
    -- The new displacement from `P x` is a nonnegative multiple of `x - P x`.
    calc
      ⟪y - projectionPoint C hC x,
          (projectionPoint C hC x + t • (x - projectionPoint C hC x)) -
            projectionPoint C hC x⟫_ℝ
          = ⟪y - projectionPoint C hC x, t • (x - projectionPoint C hC x)⟫_ℝ := by
              abel_nf
      _ = t * ⟪y - projectionPoint C hC x, x - projectionPoint C hC x⟫_ℝ := by
            rw [inner_smul_right]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hx.2 y hy)
  simpa using hray.symm

/-- If `C` is a nonempty closed convex subset of a real Hilbert space, then the
projection of every point on the ray starting at `P_C x` and pointing toward `x` remains `P_C x`.
-/
public theorem projectionPoint_ray_fixed_of_nonempty_isClosed_convex [CompleteSpace 𝓗] {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (x : 𝓗)
    {t : ℝ} (ht : 0 ≤ t) :
    projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex)
        (projectionPoint C
            (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) x +
          t •
            (x -
              projectionPoint C
                (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) x)) =
      projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) x := by
  simpa using
    projectionPoint_ray_fixed C
      (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex)
      hC_convex x ht

open scoped Pointwise in
/-- For a nonempty closed convex set `C` in a complete real inner product space,
the metric projection of `x` onto `y +ᵥ C` is `y` plus the projection of `x - y` onto `C`.
The variational inequality is preserved by translating both points in each difference. -/
public theorem projectionPoint_vadd_eq [CompleteSpace 𝓗] {C : Set 𝓗}
    (x y : 𝓗) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    projectionPoint (y +ᵥ C)
        (isChebyshev_of_nonempty_isClosed_convex
          (hC_nonempty.vadd_set)
          (by simpa [vadd_eq_add] using hC_closed.left_addCoset y)
          (hC_convex.vadd y))
        x =
      y + projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) (x - y) := by
  let hC_cheb := isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
  let hT_cheb : IsChebyshev (y +ᵥ C) :=
    isChebyshev_of_nonempty_isClosed_convex
      (hC_nonempty.vadd_set)
      (by simpa [vadd_eq_add] using hC_closed.left_addCoset y)
      (hC_convex.vadd y)
  let p := projectionPoint C hC_cheb (x - y)
  let q := y + p
  have hp_char :
      p ∈ C ∧ ∀ z ∈ C, ⟪z - p, (x - y) - p⟫_ℝ ≤ 0 :=
    (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hC_cheb hC_convex).mp rfl
  have hq_proj : q = projectionPoint (y +ᵥ C) hT_cheb x := by
    refine (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hT_cheb (hC_convex.vadd y)).mpr
      ⟨?_, ?_⟩
    · change ∃ u ∈ C, y + u = q
      exact ⟨p, hp_char.1, rfl⟩
    · intro w hw
      change ∃ z ∈ C, y + z = w at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have hsub1 : (y + z) - (y + p) = z - p := by abel_nf
      have hsub2 : x - (y + p) = (x - y) - p := by abel_nf
      simpa only [q, hsub1, hsub2] using hp_char.2 z hz
  exact hq_proj.symm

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

/-- If `p` is a best approximation to `y` in a convex subset `C` of a real inner product
space, then for every `x ∈ C` the sum of the squared distances from `y` to `p` and from `p`
to `x` is bounded by the squared distance from `y` to `x`. -/
public theorem IsBestApproximation.norm_sq_add_le {C : Set 𝓗} {y p x : 𝓗}
    (hp : IsBestApproximation y C p) (hconv : Convex ℝ C) (hx : x ∈ C) :
    ‖y - p‖ ^ 2 + ‖p - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  have hinner := ((isBestApproximation_iff_mem_and_inner_sub_right_nonpos hconv).mp hp).2 x hx
  -- The variational inequality makes the cross term in the norm expansion nonnegative.
  have hcross : 0 ≤ ⟪y - p, p - x⟫_ℝ := by
    rw [real_inner_comm, show p - x = -(x - p) by abel, inner_neg_left]
    exact neg_nonneg.mpr hinner
  have hdecomp : y - x = (y - p) + (p - x) := by abel
  rw [hdecomp, norm_add_sq_real]
  linarith

/-- Projecting `y` onto a nonempty closed convex set `C` in a complete real inner product
space does not increase its distance to any point `z ∈ C`. -/
public theorem Set.projectionPoint_norm_sub_le_of_mem [CompleteSpace 𝓗] {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (y z : 𝓗) (hz : z ∈ C) :
    ‖projectionPoint C (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) y -
      z‖ ≤ ‖y - z‖ := by
  let hC := isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
  have hsq := (projectionPoint_isBestApproximation C hC y).norm_sq_add_le hC_convex hz
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans hsq)

open scoped Topology

section

variable [CompleteSpace 𝓗] {C : Set 𝓗}
variable (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)

/-- When the projection shadows converge to `z`, the squared projection residuals
have the same limit as the squared distances to `z`, if the latter converge. -/
private theorem shadow_residual_sq_tendsto_of_shadowLimit
    (xₙ : ℕ → 𝓗) {z : 𝓗}
    (hz : Tendsto (fun n ↦ projectionPoint C
      (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) (xₙ n))
      atTop (𝓝 z))
    {a : ℝ} (ha : Tendsto (fun n ↦ ‖xₙ n - z‖ ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖xₙ n - projectionPoint C
      (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) (xₙ n)‖ ^ 2)
      atTop (𝓝 a) := by
  let P := projectionPoint C
    (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex)
  have ha_nonneg : 0 ≤ a :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ha <|
      Eventually.of_forall fun n ↦ sq_nonneg ‖xₙ n - z‖
  have hdist : Tendsto (fun n ↦ dist (xₙ n) z) atTop (𝓝 (Real.sqrt a)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using ha.sqrt
  -- The distance between the two real profiles is bounded by the shadow's distance to `z`.
  have hdefect :
      Tendsto (fun n ↦ dist (dist (xₙ n) z) (dist (xₙ n) (P (xₙ n)))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by simpa only [dist_comm z] using dist_dist_dist_le_right (xₙ n) z (P (xₙ n)))
      (tendsto_iff_dist_tendsto_zero.mp hz)
  have hresidual := hdist.congr_dist hdefect
  simpa only [dist_eq_norm, Real.sq_sqrt ha_nonneg] using hresidual.pow 2

/-- Let `C` be a nonempty closed convex subset of a real Hilbert space. If the projections
of `xₙ` onto `C` converge strongly to `z` and the squared distances from `xₙ` to `z`
and to `x ∈ C` converge to `a` and `b`, respectively, then `a + ‖x - z‖ ^ 2 ≤ b`. -/
public theorem sqNorm_limit_add_sqNorm_le_of_projectionPoint_tendsto
    (xₙ : ℕ → 𝓗) {z : 𝓗}
    (hz : Tendsto (fun n ↦ projectionPoint C
      (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) (xₙ n))
      atTop (𝓝 z))
    {x : 𝓗} (hx : x ∈ C) {a b : ℝ}
    (ha : Tendsto (fun n ↦ ‖xₙ n - z‖ ^ 2) atTop (𝓝 a))
    (hb : Tendsto (fun n ↦ ‖xₙ n - x‖ ^ 2) atTop (𝓝 b)) :
    a + ‖x - z‖ ^ 2 ≤ b := by
  let hC := isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
  let P := projectionPoint C hC
  have hresidual : Tendsto (fun n ↦ ‖xₙ n - P (xₙ n)‖ ^ 2) atTop (𝓝 a) :=
    shadow_residual_sq_tendsto_of_shadowLimit hC_nonempty hC_closed hC_convex xₙ hz ha
  have hshadow_to_x :
      Tendsto (fun n ↦ ‖P (xₙ n) - x‖ ^ 2) atTop (𝓝 (‖z - x‖ ^ 2)) :=
    (hz.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x))).norm.pow 2
  have hlimit_le : a + ‖z - x‖ ^ 2 ≤ b :=
    le_of_tendsto_of_tendsto (hresidual.add hshadow_to_x) hb <|
      Eventually.of_forall fun n ↦
        (projectionPoint_isBestApproximation C hC (xₙ n)).norm_sq_add_le hC_convex hx
  simpa only [norm_sub_rev z x] using hlimit_le

end
