/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.GradientLimits.Subdifferential
public import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import ReasLib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Support from gradient limits at interior points

Let a proper lower semicontinuous convex function on a finite-dimensional real
coordinate space be given, and let the base point lie in the interior of its
effective domain. The closed convex hull of the gradient limits at the base
point is bounded, and its support function agrees with that of the coordinate
subdifferential.

In every direction, some vector in the closure of the gradient limits has dot
product with that direction equal to the upper directional derivative.
-/

public section

open Set ReasLib
open scoped Topology

namespace ERealConvex

/-- At an interior point, the support of the closed convex hull of gradient limits
equals the support of the coordinate subdifferential. -/
theorem support_closedConvexHull_gradientLimits_eq_subdiffSupport
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ∀ y : Fin n → Real,
      SupportFunction.coordinate (closure (convexHull Real (gradientLimitVectorsAt f x))) y =
        subdifferentialSupportAt f x y := by
  intro y
  rw [← subgradientPreimage_eq_closure_convexHull_gradientLimits (f := f) hf hf_closed hx]
  exact coordinateSupport_subdiff f x y

/-- At an interior point, a vector in the closure of the gradient limits attains
the upper directional derivative in each direction. -/
theorem exists_mem_closure_gradientLimits_attaining_directional
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ∀ u : Fin n → Real, ∃ q : Fin n → Real,
      q ∈ closure (gradientLimitVectorsAt f x) ∧
        (((dotProduct q u : Real) : EReal) = upperDirectionalDerivativeAt f x u) := by
  intro u
  let G := gradientLimitVectorsAt f x
  have hHull : ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) =
      closure (convexHull ℝ G) :=
    subgradientPreimage_eq_closure_convexHull_gradientLimits (f := f) hf hf_closed hx
  obtain ⟨hHullNonempty, hHullBounded⟩ := subgradientPreimage_nonempty_bounded_of_interior f hf hx
  rw [hHull] at hHullNonempty hHullBounded
  have hG : G.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty, closure_empty] at hHullNonempty
    exact Set.not_nonempty_empty hHullNonempty
  have hGBounded : Bornology.IsBounded (closure G) :=
    hHullBounded.subset (closure_mono (subset_convexHull ℝ G))
  have hContinuous : Continuous (dotProductEquiv ℝ (Fin n) u) :=
    (dotProductEquiv ℝ (Fin n) u).continuous_of_finiteDimensional
  obtain ⟨q, hq, hMax⟩ :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hGBounded⟩).exists_isMaxOn
      (hG.mono subset_closure) hContinuous.continuousOn
  have hHalfspace : closure (convexHull ℝ G) ⊆
      {z | dotProductEquiv ℝ (Fin n) u z ≤ dotProductEquiv ℝ (Fin n) u q} := by
    apply closure_minimal _ (isClosed_le hContinuous continuous_const)
    apply convexHull_min
    · intro p hp
      exact hMax (subset_closure hp)
    · exact convex_halfSpace_le (dotProductEquiv ℝ (Fin n) u).isLinear _
  have hri : x ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ f) := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior hx
  refine ⟨q, hq, ?_⟩
  rw [upperDirectionalDerivativeAt_eq_support_of_mem_ri f
    (ReasLib.properConvexFunctionOn_univ_of_jensen f hf) hri, hHull]
  apply le_antisymm
  · exact SupportFunction.coe_dotProduct_le_coordinate
      (closure_mono (subset_convexHull ℝ G) hq)
  · apply (SupportFunction.coordinate_le_coe_iff _ _ _).2
    intro p hp
    rw [dotProduct_comm p u, dotProduct_comm q u]
    exact hHalfspace hp

/-- At an interior point, the closed convex hull of the gradient limits is bounded. -/
theorem isBounded_closedConvexHull_gradientLimits_of_interior
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    Bornology.IsBounded (closure (convexHull Real (gradientLimitVectorsAt f x))) := by
  rw [← subgradientPreimage_eq_closure_convexHull_gradientLimits (f := f) hf hf_closed hx]
  exact (subgradientPreimage_nonempty_bounded_of_interior f hf hx).2

end ERealConvex
