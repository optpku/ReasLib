/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.ClosedBox
public import ReasLib.Analysis.InnerProductSpace.HyperplaneProjection
public import ReasLib.Analysis.InnerProductSpace.Halfspace
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Analysis.Order.CoordinateBox
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Projection onto coordinate boxes

The nearest point in a finite real Euclidean box with ordered bounds is obtained by
clamping each coordinate to its interval. `EuclideanSpace.projectBox` implements this
formula, and the metric projection set is the singleton containing the clamped point.

For a box with extended-real bounds, projection onto a hyperplane intersection can
be computed by shifting the input along the hyperplane normal and projecting onto
the box, provided the shifted projection lies in the hyperplane. Intersecting a box
with a half-space preserves its projection set when the projected points already
lie in that half-space.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 11.
-/

@[expose] public section

noncomputable section

open WithLp

/-- The residual from clamping `x` to the real interval `[l, u]` has nonpositive product
with the displacement from the clamp to any `y ∈ Set.Icc l u`. -/
lemma projIcc_sub_mul_nonpos_of_mem_Icc
    (l u x y : ℝ) (hlu : l ≤ u) (hy : y ∈ Set.Icc l u) :
    (x - ((Set.projIcc l u hlu x : Set.Icc l u) : ℝ)) *
      (y - ((Set.projIcc l u hlu x : Set.Icc l u) : ℝ)) ≤ 0 := by
  by_cases hxl : x ≤ l
  · rw [Set.projIcc_of_le_left hlu hxl]
    simp
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxl) (sub_nonneg.mpr hy.1)
  · by_cases hux : u ≤ x
    · rw [Set.projIcc_of_right_le hlu hux]
      simp
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hux) (sub_nonpos.mpr hy.2)
    · have hx_mem : x ∈ Set.Icc l u := by
        exact ⟨le_of_not_ge hxl, le_of_not_ge hux⟩
      rw [Set.projIcc_of_mem (h := hlu) hx_mem]
      simp

namespace EuclideanSpace

variable {ι : Type*}

/-- Projection onto a box with ordered bounds applies interval projection in each coordinate. -/
def projectBox (lower upper : EuclideanSpace ℝ ι) (h_bounds : ∀ i, lower i ≤ upper i) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  fun x ↦ WithLp.toLp 2 (fun i ↦ (Set.projIcc (lower i) (upper i) (h_bounds i) (x i)).1)

/-- Each coordinate of the box projection is the interval clamp
`max (lower i) (min (upper i) (x i))`. -/
theorem projectBox_apply
    (lower upper : EuclideanSpace ℝ ι) (h_bounds : ∀ i, lower i ≤ upper i)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    projectBox lower upper h_bounds x i = max (lower i) (min (upper i) (x i)) := by
  simp [projectBox, Set.coe_projIcc]

/-- Box projection sends every input vector into the closed box with the given ordered bounds. -/
theorem projectBox_mem_closedBox
    (lower upper : EuclideanSpace ℝ ι) (h_bounds : ∀ i, lower i ≤ upper i)
    (x : EuclideanSpace ℝ ι) :
    projectBox lower upper h_bounds x ∈ closedBox lower upper := by
  refine (mem_closedBox_iff lower upper (projectBox lower upper h_bounds x)).2 ?_
  intro i
  exact (Set.projIcc (lower i) (upper i) (h_bounds i) (x i)).2

end EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The nearest points in an ordered coordinate interval in finite real Euclidean space
form the singleton obtained by clamping each coordinate with `Set.projIcc`. -/
lemma projection_mapping_Icc_eq_singleton_coordinatewiseClamp
    (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i) (x : EuclideanSpace ℝ ι) :
    P[((fun y : EuclideanSpace ℝ ι ↦ y.ofLp) ⁻¹' Set.Icc l u)] x =
      {WithLp.toLp (p := (2 : ENNReal))
        (fun i ↦ ((Set.projIcc (l i) (u i) (hlu i) (x.ofLp i) : Set.Icc (l i) (u i)) : ℝ))} := by
  let C : Set (EuclideanSpace ℝ ι) := (fun y ↦ y.ofLp) ⁻¹' Set.Icc l u
  let p := EuclideanSpace.projectBox (toLp 2 l) (toLp 2 u) hlu x
  have hconvex : Convex ℝ C :=
    (convex_Icc l u).linear_preimage ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)
  have hp : p ∈ C := by
    have hp_coord := (EuclideanSpace.mem_closedBox_iff (toLp 2 l) (toLp 2 u) p).1
      (EuclideanSpace.projectBox_mem_closedBox (toLp 2 l) (toLp 2 u) hlu x)
    exact ⟨fun i ↦ (hp_coord i).1, fun i ↦ (hp_coord i).2⟩
  change P[C] x = {p}
  refine (projection_mapping_eq_singleton_iff_inner_le_zero C hconvex x hp).2 ?_
  intro y hy
  have hy_interval : y.ofLp ∈ Set.Icc l u := hy
  -- Compare each coordinate with its interval clamp and sum the nonpositive products.
  change inner ℝ (toLp 2 (x.ofLp - p.ofLp)) (toLp 2 (y.ofLp - p.ofLp)) ≤ 0
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct]
  exact Finset.sum_nonpos fun i _ ↦ by
    simpa only [p, EuclideanSpace.projectBox, WithLp.ofLp_toLp, Pi.sub_apply, mul_comm] using
      projIcc_sub_mul_nonpos_of_mem_Icc
        (l i) (u i) (x.ofLp i) (y.ofLp i) (hlu i) ⟨hy_interval.1 i, hy_interval.2 i⟩

/-- If the Euclidean projection of `x - μ • toLp 2 a` onto the pulled-back box lies in the
coordinate hyperplane, it equals the projection of `x` onto the pulled-back hyperplane-box
intersection. The extended-real bounds are arbitrary, and the box may be empty. -/
theorem projection_mapping_hyperplane_inter_box_eq_shifted_box
    (a : (ι → ℝ)) (b : ℝ) (l u : ι → EReal) (x : (EuclideanSpace ℝ ι)) (μ : ℝ)
    (hμ : P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u])] (x - μ • toLp 2 a) ⊆
      ((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' coordinateHyperplane a b)) :
    P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' (coordinateHyperplane a b ∩ Box[l,u]))] x =
      P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u])] (x - μ • toLp 2 a) := by
  by_cases hbox : (Box[l,u] : Set (ι → ℝ)).Nonempty
  · have hpreimage_nonempty :
        (((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u]) : Set (EuclideanSpace ℝ ι)).Nonempty :=
      preimage_box_nonempty_of_box_nonempty l u hbox
    have hpreimage_closed :
        IsClosed (((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u]) : Set (EuclideanSpace ℝ ι)) := by
      -- Closedness is preserved under the continuous coordinate-view map `ofLp`.
      exact
        (isClosed_box l u).preimage
          (PiLp.continuous_ofLp (p := (2 : ENNReal)) (β := fun _ : ι ↦ ℝ))
    have hproj_nonempty :
        (P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u])] (x - μ • toLp 2 a)).Nonempty :=
      projection_mapping_nonempty_of_nonempty_isClosed
        (((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' Box[l,u]))
        hpreimage_nonempty hpreimage_closed (x - μ • toLp 2 a)
    -- The shifted box projection is nonempty, so the coordinate hyperplane transport theorem
    -- applies directly.
    exact
      projection_mapping_coordinateHyperplane_inter_eq_shifted
        a b (Box[l,u]) x μ hproj_nonempty hμ
  · have hbox_empty : (Box[l,u] : Set (ι → ℝ)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hbox
    -- If the box is empty, both the box and the hyperplane-box intersection have empty
    -- projection owners after pullback.
    ext y
    simp [projection_mapping, hbox_empty]

/-- If every point in the projection of `x` onto the coordinate box `Box[l,u]` lies in
`coordinateHalfSpace a b`, then intersecting the box with that half-space leaves the
projection set unchanged. The statement includes the empty-box case. -/
theorem projection_mapping_inter_box_eq_of_subset
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (b : ℝ) (l u : ι → EReal)
    (x : ι → ℝ)
    (hfeas : P[Box[l,u]] x ⊆ coordinateHalfSpace a b) :
    P[(coordinateHalfSpace a b ∩ Box[l,u])] x =
      P[Box[l,u]] x := by
  by_cases hbox : (Box[l,u] : Set (ι → ℝ)).Nonempty
  · have hproj_nonempty : (P[Box[l,u]] x).Nonempty :=
      projection_mapping_nonempty_of_nonempty_isClosed (Box[l,u]) hbox (isClosed_box l u) x
    simpa [Set.inter_comm] using
      projection_mapping_inter_eq_of_projection_mapping_subset
        (Box[l,u]) (coordinateHalfSpace a b) x hproj_nonempty hfeas
  · have hbox_empty : (Box[l,u] : Set (ι → ℝ)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hbox
    simp [hbox_empty]
