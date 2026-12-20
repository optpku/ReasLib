/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import ReasLib.Topology.MetricSpace.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Best approximation in a submodule and its ambient space

If a set lies in a submodule admitting orthogonal projection, projecting a
point onto that submodule first preserves its nearest points in the set.
The squared norm of the orthogonal residual adds the same constant to the
squared distance to every candidate.

Existence of a nearest point for every input, or proximinality, is therefore
equivalent in the submodule and in the ambient space. In a real Hilbert
space this applies in particular to the closed linear span of the set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 3.
-/

public section

universe u

open scoped InnerProductSpace

section MetricHelpers

variable {X : Type u} [MetricSpace X]

/-- A point realizes `Metric.infDist` exactly when it is no farther
than every other point of the set. -/
private lemma dist_eq_infDist_iff_forall_dist_le {S : Set X} {x p : X} (hp : p ∈ S) :
    dist x p = Metric.infDist x S ↔ ∀ z ∈ S, dist x p ≤ dist x z := by
  refine ⟨?_, ?_⟩
  · intro h z hz
    -- Rewriting by the realized infimum turns the claim into the standard lower bound.
    rw [h]
    exact Metric.infDist_le_dist_of_mem hz
  · intro h
    -- The minimizing inequalities give both bounds on `Metric.infDist`.
    refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hp)
    exact (Metric.le_infDist ⟨p, hp⟩).2 fun z hz ↦ h z hz

end MetricHelpers

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

namespace Submodule

/-- For points in the submodule `V`, the squared distance to `x` splits into
the squared distance to the orthogonal projection of `x` plus the squared norm of the fixed orthogonal residual. -/
private lemma dist_sq_eq_dist_sq_projection_add_residual_sq
    (V : Submodule ℝ 𝓗) [V.HasOrthogonalProjection] {x z : 𝓗} (hz : z ∈ V) :
    dist x z ^ 2 =
      dist (V.starProjection x) z ^ 2 +
        ‖x - V.starProjection x‖ ^ 2 := by
  have hpyth :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection (x - z) V
  have hz' : V.starProjection z = z := by
    -- Projecting a vector already in the subspace does nothing.
    exact Submodule.starProjection_mem_subspace_eq_self ⟨z, hz⟩
  have horth : Vᗮ.starProjection z = 0 := by
    -- The orthogonal-complement projection vanishes on the subspace itself.
    exact Submodule.starProjection_orthogonal_apply_eq_zero hz
  have hres :
      Vᗮ.starProjection x = x - V.starProjection x := by
    -- The orthogonal component is the residual after subtracting the projection.
    exact Submodule.starProjection_orthogonal_val x
  calc
    dist x z ^ 2 = ‖x - z‖ ^ 2 := by
      rw [dist_eq_norm]
    _ = ‖V.starProjection (x - z)‖ ^ 2 +
          ‖Vᗮ.starProjection (x - z)‖ ^ 2 := hpyth
    _ = ‖V.starProjection x - z‖ ^ 2 +
          ‖Vᗮ.starProjection x -
            Vᗮ.starProjection z‖ ^ 2 := by
      rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub, hz']
    _ = ‖Vᗮ.starProjection x - Vᗮ.starProjection z‖ ^ 2 +
          ‖V.starProjection x - z‖ ^ 2 := by
      ring
    _ = ‖Vᗮ.starProjection x‖ ^ 2 +
          ‖V.starProjection x - z‖ ^ 2 := by
      rw [horth, sub_zero]
    _ = ‖x - V.starProjection x‖ ^ 2 +
          dist (V.starProjection x) z ^ 2 := by
      rw [hres, dist_eq_norm]
    _ = dist (V.starProjection x) z ^ 2 +
          ‖x - V.starProjection x‖ ^ 2 := by
      ring

/-- For points in the submodule `V`, comparing their distances to `x`
is equivalent to comparing their distances to the projection of `x` onto `V`. -/
private lemma projection_dist_le_iff
    (V : Submodule ℝ 𝓗) [V.HasOrthogonalProjection] {x p z : 𝓗} (hp : p ∈ V) (hz : z ∈ V) :
    dist x p ≤ dist x z ↔
      dist (V.starProjection x) p ≤ dist (V.starProjection x) z := by
  have hpdecomp :
      dist x p ^ 2 =
        dist (V.starProjection x) p ^ 2 +
          ‖x - V.starProjection x‖ ^ 2 :=
    dist_sq_eq_dist_sq_projection_add_residual_sq V hp
  have hzdecomp :
      dist x z ^ 2 =
        dist (V.starProjection x) z ^ 2 +
          ‖x - V.starProjection x‖ ^ 2 :=
    dist_sq_eq_dist_sq_projection_add_residual_sq V hz
  have hxp_nonneg : 0 ≤ dist x p := dist_nonneg
  have hxz_nonneg : 0 ≤ dist x z := dist_nonneg
  have hpp_nonneg : 0 ≤ dist (V.starProjection x) p := dist_nonneg
  have hpz_nonneg : 0 ≤ dist (V.starProjection x) z := dist_nonneg
  constructor
  · intro h
    -- Squaring preserves the inequality because all distances are nonnegative.
    have hsquare : dist x p ^ 2 ≤ dist x z ^ 2 := by
      nlinarith
    have hprojSquare :
        dist (V.starProjection x) p ^ 2 ≤
          dist (V.starProjection x) z ^ 2 := by
      nlinarith [hpdecomp, hzdecomp, hsquare]
    nlinarith
  · intro h
    -- The same cancellation works in reverse because the residual term is identical.
    have hsquare :
        dist (V.starProjection x) p ^ 2 ≤
          dist (V.starProjection x) z ^ 2 := by
      nlinarith
    have hxSquare : dist x p ^ 2 ≤ dist x z ^ 2 := by
      nlinarith [hpdecomp, hzdecomp, hsquare]
    nlinarith

/-- For a subset of a submodule, a point in the subtype preimage realizes the distance to
that preimage exactly when it realizes the ambient distance to the original set. -/
private lemma dist_eq_infDist_preimage_iff_ambient
    (V : Submodule ℝ 𝓗) (C : Set 𝓗) (hCV : C ⊆ (V : Set 𝓗))
    {v p : V} (hp : (p : 𝓗) ∈ C) :
    dist v p = Metric.infDist v (Subtype.val ⁻¹' C : Set V) ↔
      dist (v : 𝓗) (p : 𝓗) = Metric.infDist (v : 𝓗) C := by
  have hp' : p ∈ (Subtype.val ⁻¹' C : Set V) := hp
  rw [dist_eq_infDist_iff_forall_dist_le hp', dist_eq_infDist_iff_forall_dist_le hp]
  constructor
  · intro h z hz
    -- An ambient competitor in `C` belongs to the submodule by containment.
    exact h ⟨z, hCV hz⟩ hz
  · intro h z hz
    -- The induced metric agrees with the ambient metric on subtype competitors.
    exact h (z : 𝓗) hz

/-- If `C` lies in a submodule `V` admitting orthogonal projection, the set-valued projector
onto `C` is unchanged by first projecting onto `V`. -/
theorem setValuedProjector_eq_comp_starProjection
    (V : Submodule ℝ 𝓗) [V.HasOrthogonalProjection] (C : Set 𝓗)
    (hCV : C ⊆ (V : Set 𝓗)) :
    setValuedProjector C = setValuedProjector C ∘ V.starProjection := by
  funext x
  ext p
  rw [Function.comp_apply, mem_setValuedProjector_iff, mem_setValuedProjector_iff]
  constructor
  · intro hp
    have hpmin := (dist_eq_infDist_iff_forall_dist_le hp.1).mp hp.2
    refine ⟨hp.1, (dist_eq_infDist_iff_forall_dist_le hp.1).mpr ?_⟩
    -- The fixed orthogonal residual cancels from the comparison with each competitor.
    intro z hz
    exact (projection_dist_le_iff V (hCV hp.1) (hCV hz)).mp (hpmin z hz)
  · intro hp
    have hpmin := (dist_eq_infDist_iff_forall_dist_le hp.1).mp hp.2
    refine ⟨hp.1, (dist_eq_infDist_iff_forall_dist_le hp.1).mpr ?_⟩
    intro z hz
    exact (projection_dist_le_iff V (hCV hp.1) (hCV hz)).mpr (hpmin z hz)

/-- If `C` lies in a submodule `V` admitting orthogonal projection, it is proximinal in
the ambient space exactly when its preimage in `V` is proximinal. -/
theorem isProximinalIn_iff_subtype_preimage
    (V : Submodule ℝ 𝓗) [V.HasOrthogonalProjection] (C : Set 𝓗)
    (hCV : C ⊆ (V : Set 𝓗)) :
    IsProximinalIn C ↔ IsProximinalIn (Subtype.val ⁻¹' C : Set V) := by
  rw [isProximinalIn_iff_forall_setValuedProjector_nonempty C,
    isProximinalIn_iff_forall_setValuedProjector_nonempty (Subtype.val ⁻¹' C : Set V)]
  constructor
  · intro hprox v
    obtain ⟨p, hp⟩ := hprox (v : 𝓗)
    obtain ⟨hpC, hpdist⟩ := mem_setValuedProjector_iff.mp hp
    -- An ambient best approximation lies in the submodule and remains minimizing there.
    let q : V := ⟨p, hCV hpC⟩
    exact ⟨q, mem_setValuedProjector_iff.mpr
      ⟨hpC, (dist_eq_infDist_preimage_iff_ambient V C hCV (v := v) (p := q) hpC).mpr hpdist⟩⟩
  · intro hprox x
    let v : V := V.orthogonalProjectionOnto x
    obtain ⟨q, hq⟩ := hprox v
    obtain ⟨hqC, hqdist⟩ := mem_setValuedProjector_iff.mp hq
    have hqProj : (q : 𝓗) ∈ setValuedProjector C (V.starProjection x) := by
      rw [← coe_orthogonalProjectionOnto_apply]
      exact mem_setValuedProjector_iff.mpr
        ⟨hqC, (dist_eq_infDist_preimage_iff_ambient V C hCV hqC).mp hqdist⟩
    -- The projector identity lifts the best approximation back to the original point.
    rw [congrFun (V.setValuedProjector_eq_comp_starProjection C hCV) x]
    exact ⟨q, hqProj⟩

end Submodule

/-- For a nonempty set `C` in a complete real inner product space, the set-valued projector
onto `C` is unchanged by first projecting onto its closed linear span. Moreover, `C` is
proximinal in the ambient space exactly when its preimage in the closed span is proximinal. -/
theorem setValuedProjector_closedSpan [CompleteSpace 𝓗]
    (C : Set 𝓗) (_hC : C.Nonempty) :
    setValuedProjector C =
        setValuedProjector C ∘ ((Submodule.span ℝ C).topologicalClosure).starProjection ∧
      (IsProximinalIn C ↔
        IsProximinalIn (Subtype.val ⁻¹' C : Set ((Submodule.span ℝ C).topologicalClosure))) := by
  -- Every point of `C` lies in its closure, which is contained in the closed linear span.
  have hCV : C ⊆ ((Submodule.span ℝ C).topologicalClosure : Set 𝓗) :=
    fun _ hz ↦ Submodule.closure_subset_topologicalClosure_span C (subset_closure hz)
  exact ⟨Submodule.setValuedProjector_eq_comp_starProjection _ C hCV,
    Submodule.isProximinalIn_iff_subtype_preimage _ C hCV⟩
