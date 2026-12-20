/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polar.Coordinate
public import ReasLib.Analysis.InnerProductSpace.Halfspace
import ReasLib.Analysis.Convex.SupportFunction.Family
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
import ReasLib.Analysis.Convex.EpigraphHull.Sublevel
import ReasLib.Analysis.Convex.Sublevel.RelativeInterior

/-!
# Unit polars of unions and intersections

In finite real coordinates, taking the one-sided unit polar of the convex
hull of a union gives the intersection of the individual unit polars.
For a nonempty family of convex sets whose closures contain the origin,
the unit polar of the intersection of the closures is the closed convex
hull of the union of the individual polars.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 16.
-/

public section

/-- The unit polar of a convexified union is the intersection of the unit polars. -/
theorem coordinate_polar_convexHull_iUnion {n : ℕ} {ι : Sort _}
    (C : ι → Set (Fin n → ℝ)) :
    {xStar : Fin n → ℝ | ∀ x ∈ convexHull ℝ (⋃ i, C i), (dotProduct x xStar : ℝ) ≤ 1} =
      ⋂ i, {xStar : Fin n → ℝ | ∀ x ∈ C i, (dotProduct x xStar : ℝ) ≤ 1} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro hp i x hx
    exact hp x (subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i, hx⟩))
  · intro hp
    apply convexHull_min _ (convex_dotProduct_le n p 1)
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hp i x hi

/-- For a nonempty family of convex sets whose closures all contain zero, the one-sided
unit polar of the intersection of their closures is the closed convex hull of the union
of their unit polars. -/
theorem coordinate_polar_iInter_closures {n : ℕ} {ι : Sort _}
    [Nonempty ι] (C : ι → Set (Fin n → ℝ)) (hC : ∀ i, Convex ℝ (C i))
    (h0 : (0 : Fin n → ℝ) ∈ ⋂ i, closure (C i)) (hInter : (⋂ i, closure (C i)).Nonempty) :
    {xStar : Fin n → ℝ | ∀ x ∈ (⋂ i, closure (C i)), (dotProduct x xStar : ℝ) ≤ 1} =
      closure
        (convexHull ℝ (⋃ i, {xStar : Fin n → ℝ | ∀ x ∈ C i, (dotProduct x xStar : ℝ) ≤ 1})) := by
  classical
  have hCne : ∀ i, (C i).Nonempty := by
    intro i
    rcases hInter with ⟨x0, hx0⟩
    have hx0i : x0 ∈ closure (C i) := (Set.mem_iInter.1 hx0 i)
    by_contra hne
    have hCi : C i = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    simp [hCi] at hx0i
  let g : ι → (Fin n → ℝ) → EReal := fun i => SupportFunction.coordinate (C i)
  let h := convexHullFunctionFamily g
  have hsupport : SupportFunction.coordinate (⋂ i, closure (C i)) = convexFunctionClosure h :=
    SupportFunction.coordinate_iInter_closures_eq_closure_hull (C := C) hC hCne
  have hproper :
      ProperConvexFunctionOn Set.univ h ∧ iInf (fun x => h x) < (1 : EReal) :=
    SupportFunction.proper_hull_of_common_closure_point (C := C) hC hInter
  have hpos : ∀ i, PositivelyHomogeneous (g i) := fun i =>
    (SupportFunction.coordinate_closedProperConvex_posHom (C i) (hCne i) (hC i)).2.2
  have hnonneg : ∀ i x, (0 : EReal) ≤ g i x := by
    intro i x
    have h0i := Set.mem_iInter.mp h0 i
    simpa only [g, SupportFunction.coordinate_closure] using
      SupportFunction.coordinate_nonneg_of_zero_mem h0i x
  have hunion :
      (⋃ i, {x : Fin n → ℝ | g i x ≤ (1 : EReal)}) =
        ⋃ i, {p : Fin n → ℝ | ∀ x ∈ C i, dotProduct x p ≤ 1} := by
    simp only [g, SupportFunction.coordinate_sublevel_one_eq_polarSet]
  calc
    _ = {p : Fin n → ℝ | SupportFunction.coordinate (⋂ i, closure (C i)) p ≤ (1 : EReal)} :=
      (SupportFunction.coordinate_sublevel_one_eq_polarSet (C := ⋂ i, closure (C i))).symm
    _ = {p : Fin n → ℝ | convexFunctionClosure h p ≤ (1 : EReal)} := by rw [hsupport]
    _ = closure {p : Fin n → ℝ | h p ≤ (1 : EReal)} := by
      simpa only [EReal.coe_one] using
        (ERealConvex.closure_sublevel_eq_sublevel_closure hproper.1
          (α := 1) (by simpa only [EReal.coe_one] using hproper.2)).symm
    _ = closure (convexHull ℝ (⋃ i, {p : Fin n → ℝ | g i p ≤ (1 : EReal)})) :=
      ERealConvex.closure_hull_unitSublevel_eq_closed_hull g hpos hnonneg
    _ = _ := by rw [hunion]
