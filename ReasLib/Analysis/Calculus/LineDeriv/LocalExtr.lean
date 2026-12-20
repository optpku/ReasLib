/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import ReasLib.Analysis.Calculus.TangentCone.Convex
public import ReasLib.Analysis.Convex.Homogeneity

/-!
# Line derivatives at constrained minima

At a local minimizer, a within-set line derivative is nonnegative in any
direction whose positive ray remains feasible for sufficiently small steps.
For convex feasible sets, this applies to displacements toward other
feasible points and extends to directions in the positive tangent cone.
The module gives the corresponding conditions for global minimizers.
-/

public section

open scoped Pointwise Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lineDerivWithin_nonneg_of_slice_localMin
    {Q : Set E} {f : E → ℝ} {xStar d : E}
    (hmin : IsLocalMinOn (fun t : ℝ ↦ f (xStar + t • d))
      ((fun t : ℝ ↦ xStar + t • d) ⁻¹' Q) 0)
    (hd : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q)
    (hline : LineDifferentiableWithinAt ℝ f Q xStar d) :
    0 ≤ lineDerivWithin ℝ f Q xStar d := by
  let T : Set ℝ := ((fun t : ℝ ↦ xStar + t • d) ⁻¹' Q)
  let g : ℝ → ℝ := fun t ↦ f (xStar + t • d)
  have hone : (1 : ℝ) ∈ posTangentConeAt T (0 : ℝ) := by
    -- Eventual positive feasibility says that the right half-line direction belongs to the slice
    -- tangent cone at the origin.
    apply mem_posTangentConeAt_of_frequently_mem
    simpa only [T, zero_add, smul_eq_mul, mul_one, Set.mem_preimage] using hd.frequently
  have hderiv : HasDerivWithinAt g (lineDerivWithin ℝ f Q xStar d) T 0 := by
    -- The within-set line derivative is exactly the one-dimensional derivative of the slice.
    exact hline.hasLineDerivWithinAt
  -- Apply the one-sided Fermat rule on the scalar slice.
  simpa using
    hmin.hasFDerivWithinAt_nonneg hderiv.hasFDerivWithinAt hone

namespace IsLocalMinOn

/-- At a local minimizer `xStar ∈ Q` of `f` on `Q`, the within-set line derivative in direction `d`
is nonnegative if it exists and the positive ray in direction `d` stays in `Q` near `xStar`. -/
theorem lineDerivWithin_nonneg_of_eventually_feasible
    {Q : Set E} {f : E → ℝ} {xStar d : E}
    (hxStar : xStar ∈ Q) (hmin : IsLocalMinOn f Q xStar)
    (hd : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q)
    (hline : LineDifferentiableWithinAt ℝ f Q xStar d) :
    0 ≤ lineDerivWithin ℝ f Q xStar d := by
  let φ : ℝ → E := fun t ↦ xStar + t • d
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  have hminφ : IsLocalMinOn f Q (φ 0) := by
    simpa [φ] using hmin
  have hzero : (0 : ℝ) ∈ φ ⁻¹' Q := by
    simpa [φ] using hxStar
  have hpre : φ ⁻¹' Q ⊆ φ ⁻¹' Q := by
    intro t ht
    exact ht
  have hminT : IsLocalMinOn (f ∘ φ) (φ ⁻¹' Q) 0 :=
    hminφ.comp_continuousOn hpre hφ_cont.continuousOn hzero
  exact lineDerivWithin_nonneg_of_slice_localMin hminT hd hline

/-- If `xStar` locally minimizes `f` on a convex set `Q` and belongs to `Q`, the within-set line
derivative along the displacement `x - xStar` to any `x ∈ Q` is nonnegative, provided the
within-set line derivative exists in each eventually feasible positive-ray direction. -/
theorem lineDerivWithin_sub_nonneg
    {Q : Set E} {f : E → ℝ} {xStar x : E}
    (hxStar : xStar ∈ Q) (hQ_convex : Convex ℝ Q) (hmin : IsLocalMinOn f Q xStar)
    (hline :
      ∀ d : E,
        (∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q) →
          LineDifferentiableWithinAt ℝ f Q xStar d)
    (hx : x ∈ Q) :
    0 ≤ lineDerivWithin ℝ f Q xStar (x - xStar) := by
  have h01 : (0 : ℝ) < 1 := by
    norm_num
  have hlt : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    exact nhdsWithin_le_nhds (Iio_mem_nhds h01)
  have hd : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • (x - xStar) ∈ Q := by
    -- Convexity keeps the whole segment from `xStar` to `x` feasible for `0 < β < 1`.
    filter_upwards [self_mem_nhdsWithin, hlt] with β hβpos hβlt
    have hseg : xStar + β • (x - xStar) ∈ segment ℝ xStar x := by
      rw [segment_eq_image']
      exact ⟨β, ⟨le_of_lt hβpos, le_of_lt hβlt⟩, rfl⟩
    exact hQ_convex.segment_subset hxStar hx hseg
  exact lineDerivWithin_nonneg_of_eventually_feasible hxStar hmin hd (hline (x - xStar) hd)

/-- At a local minimizer `xStar ∈ Q` on a convex set `Q`, the within-set line derivative
is nonnegative on the pointed cone hull of feasible displacements `Q -ᵥ {xStar}`, provided
the direction map is positively homogeneous of degree one and the derivative exists in every
eventually feasible positive-ray direction. -/
theorem lineDerivWithin_nonneg_of_mem_pointedConeHull_vsub_singleton
    {Q : Set E} {f : E → ℝ} {xStar p : E}
    (hxStar : xStar ∈ Q) (hQ_convex : Convex ℝ Q) (hmin : IsLocalMinOn f Q xStar)
    (hline_hom : IsPositivelyHomogeneousOn 1 Set.univ (lineDerivWithin ℝ f Q xStar))
    (hline :
      ∀ d : E,
        (∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q) →
          LineDifferentiableWithinAt ℝ f Q xStar d)
    (hp : p ∈ PointedCone.hull ℝ (Q -ᵥ ({xStar} : Set E))) :
    0 ≤ lineDerivWithin ℝ f Q xStar p := by
  let S : Set E := Q -ᵥ ({xStar} : Set E)
  have hS_convex : Convex ℝ S := by
    simpa [S, Set.vsub_singleton, vsub_eq_sub] using hQ_convex.sub (convex_singleton xStar)
  have hxSingleton : xStar ∈ ({xStar} : Set E) := by
    simp
  have hz : xStar -ᵥ xStar = (0 : E) := by
    simp [vsub_eq_sub]
  have hS_zero : (0 : E) ∈ S := by
    -- The zero displacement belongs to the displacement set because `xStar ∈ Q`.
    exact ⟨xStar, hxStar, xStar, hxSingleton, hz⟩
  have hconvexHull_pointed : (ConvexCone.hull ℝ S).Pointed :=
    ConvexCone.subset_hull hS_zero
  have hpointedHull_eq_convexHull : (PointedCone.hull ℝ S : Set E) = ConvexCone.hull ℝ S := by
    -- For a convex set containing `0`, the pointed hull agrees with the convex cone hull.
    ext v
    constructor
    · intro hv
      let C : PointedCone ℝ E := (ConvexCone.hull ℝ S).toPointedCone hconvexHull_pointed
      have hspan : PointedCone.hull ℝ S ≤ C := by
        refine Submodule.span_le.2 ?_
        intro y hy
        exact ConvexCone.subset_hull hy
      exact hspan hv
    · intro hv
      have hconvexHull_le : ConvexCone.hull ℝ S ≤ (PointedCone.hull ℝ S : ConvexCone ℝ E) := by
        exact ConvexCone.hull_min (fun y hy ↦ PointedCone.subset_hull hy)
      exact hconvexHull_le hv
  have hpS : p ∈ (PointedCone.hull ℝ S : Set E) := by
    simpa [S] using hp
  have hp' : p ∈ ConvexCone.hull ℝ S := by
    simpa [hpointedHull_eq_convexHull] using hpS
  rcases (ConvexCone.mem_hull_of_convex hS_convex).mp hp' with ⟨r, hr, y, hy, rfl⟩
  have hy' : y ∈ (· -ᵥ xStar) '' Q := by
    simpa [S, Set.vsub_singleton] using hy
  rcases hy' with ⟨x, hx, rfl⟩
  have hdisp :
      0 ≤ lineDerivWithin ℝ f Q xStar (x - xStar) :=
    lineDerivWithin_sub_nonneg hxStar hQ_convex hmin hline hx
  have hmap :
      lineDerivWithin ℝ f Q xStar (r • (x - xStar)) =
        r * lineDerivWithin ℝ f Q xStar (x - xStar) := by
    -- Positive homogeneity converts the displacement estimate into a conical estimate.
    let rr : NNReal := ⟨r, hr.le⟩
    have hrr : (rr : ℝ) = r := rfl
    simpa only [NNReal.smul_def, Real.rpow_eq_pow, Real.rpow_one, smul_eq_mul, hrr] using
      hline_hom.map_smul (Set.mem_univ (x - xStar)) rr
  change 0 ≤ lineDerivWithin ℝ f Q xStar (r • (x - xStar))
  rw [hmap]
  exact mul_nonneg hr.le hdisp

/-- At a local minimizer `xStar ∈ Q` on a convex set `Q`, the within-set line derivative
is nonnegative on the positive tangent cone if the direction map is continuous and positively
homogeneous of degree one and the derivative exists in every eventually feasible positive-ray
direction. -/
theorem lineDerivWithin_nonneg_of_mem_posTangentConeAt
    {Q : Set E} {f : E → ℝ} {xStar : E}
    (hxStar : xStar ∈ Q) (hQ_convex : Convex ℝ Q) (hmin : IsLocalMinOn f Q xStar)
    (hline_cont : Continuous (lineDerivWithin ℝ f Q xStar))
    (hline_hom : IsPositivelyHomogeneousOn 1 Set.univ (lineDerivWithin ℝ f Q xStar))
    (hline :
      ∀ d : E,
        (∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q) →
          LineDifferentiableWithinAt ℝ f Q xStar d)
    (p : E) (hp : p ∈ posTangentConeAt Q xStar) :
    0 ≤ lineDerivWithin ℝ f Q xStar p := by
  let C : Set E := {q : E | 0 ≤ lineDerivWithin ℝ f Q xStar q}
  have hclosed : IsClosed C := by
    -- Continuity of the derivative map makes the nonnegative half-space preimage closed.
    change IsClosed (lineDerivWithin ℝ f Q xStar ⁻¹' Set.Ici 0)
    exact isClosed_Ici.preimage hline_cont
  have hsubset :
      (PointedCone.hull ℝ (Q -ᵥ ({xStar} : Set E)) : Set E) ⊆ C := by
    -- The cone-hull helper covers the dense generating cone of the tangent cone.
    intro q hq
    exact lineDerivWithin_nonneg_of_mem_pointedConeHull_vsub_singleton
      hxStar hQ_convex hmin hline_hom hline hq
  have hp' : p ∈ closure ((PointedCone.hull ℝ (Q -ᵥ ({xStar} : Set E)) : Set E)) := by
    -- The positive tangent cone is the closure of the pointed hull.
    rw [posTangentConeAt_eq_closure_pointedConeHull_vsub_singleton Q hQ_convex xStar hxStar] at hp
    simpa using hp
  have hclosure : closure ((PointedCone.hull ℝ (Q -ᵥ ({xStar} : Set E)) : Set E)) ⊆ C := by
    exact hclosed.closure_subset_iff.2 hsubset
  exact hclosure hp'

end IsLocalMinOn

namespace IsMinOn

/-- At a global minimizer `xStar` of `f` on `Q`, the within-set line derivative in direction `d`
is nonnegative if it exists and the positive ray in direction `d` stays in `Q` near `xStar`. -/
theorem lineDerivWithin_nonneg_of_eventually_feasible
    {Q : Set E} {f : E → ℝ} {xStar d : E}
    (hmin : IsMinOn f Q xStar)
    (hd : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q)
    (hline : LineDifferentiableWithinAt ℝ f Q xStar d) :
    0 ≤ lineDerivWithin ℝ f Q xStar d := by
  let T : Set ℝ := ((fun t : ℝ ↦ xStar + t • d) ⁻¹' Q)
  let g : ℝ → ℝ := fun t ↦ f (xStar + t • d)
  have hminT : IsMinOn g T 0 := by
    -- Restrict the global minimum to the scalar slice through `xStar` in direction `d`.
    intro t ht
    change xStar + t • d ∈ Q at ht
    change f (xStar + (0 : ℝ) • d) ≤ f (xStar + t • d)
    rw [zero_smul, add_zero]
    exact hmin ht
  exact lineDerivWithin_nonneg_of_slice_localMin hminT.isLocalMinOn hd hline

/-- If `xStar` minimizes `f` on a convex set `Q` and belongs to `Q`, the within-set line
derivative along the displacement `x - xStar` to any `x ∈ Q` is nonnegative, provided the
within-set line derivative exists in each eventually feasible positive-ray direction. -/
theorem lineDerivWithin_sub_nonneg
    {Q : Set E} {f : E → ℝ} {xStar x : E}
    (hxStar : xStar ∈ Q) (hQ_convex : Convex ℝ Q) (hmin : IsMinOn f Q xStar)
    (hline :
      ∀ d : E,
        (∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q) →
          LineDifferentiableWithinAt ℝ f Q xStar d)
    (hx : x ∈ Q) :
    0 ≤ lineDerivWithin ℝ f Q xStar (x - xStar) :=
  IsLocalMinOn.lineDerivWithin_sub_nonneg
    hxStar hQ_convex hmin.isLocalMinOn hline hx

/-- At a global minimizer `xStar ∈ Q` on a convex set `Q`, the within-set line derivative
is nonnegative on the pointed cone hull of feasible displacements `Q -ᵥ {xStar}`, provided
the direction map is positively homogeneous of degree one and the derivative exists in every
eventually feasible positive-ray direction. -/
theorem lineDerivWithin_nonneg_of_mem_pointedConeHull_vsub_singleton
    {Q : Set E} {f : E → ℝ} {xStar p : E}
    (hxStar : xStar ∈ Q) (hQ_convex : Convex ℝ Q) (hmin : IsMinOn f Q xStar)
    (hline_hom : IsPositivelyHomogeneousOn 1 Set.univ (lineDerivWithin ℝ f Q xStar))
    (hline :
      ∀ d : E,
        (∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q) →
          LineDifferentiableWithinAt ℝ f Q xStar d)
    (hp : p ∈ PointedCone.hull ℝ (Q -ᵥ ({xStar} : Set E))) :
    0 ≤ lineDerivWithin ℝ f Q xStar p :=
  IsLocalMinOn.lineDerivWithin_nonneg_of_mem_pointedConeHull_vsub_singleton
    hxStar hQ_convex hmin.isLocalMinOn hline_hom hline hp

/-- At a global minimizer `xStar ∈ Q` on a convex set `Q`, the within-set line derivative
is nonnegative on the positive tangent cone if the direction map is continuous and positively
homogeneous of degree one and the derivative exists in every eventually feasible positive-ray
direction. -/
theorem lineDerivWithin_nonneg_of_mem_posTangentConeAt
    {Q : Set E} {f : E → ℝ} {xStar : E}
    (hxStar : xStar ∈ Q) (hQ_convex : Convex ℝ Q) (hmin : IsMinOn f Q xStar)
    (hline_cont : Continuous (lineDerivWithin ℝ f Q xStar))
    (hline_hom : IsPositivelyHomogeneousOn 1 Set.univ (lineDerivWithin ℝ f Q xStar))
    (hline :
      ∀ d : E,
        (∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q) →
          LineDifferentiableWithinAt ℝ f Q xStar d)
    (p : E) (hp : p ∈ posTangentConeAt Q xStar) :
    0 ≤ lineDerivWithin ℝ f Q xStar p :=
  IsLocalMinOn.lineDerivWithin_nonneg_of_mem_posTangentConeAt
    hxStar hQ_convex hmin.isLocalMinOn hline_cont hline_hom hline p hp

end IsMinOn
