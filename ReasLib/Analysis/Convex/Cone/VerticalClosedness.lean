/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.HalfspaceSystem
public import ReasLib.Analysis.Convex.Cone.VerticalHull
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
public import ReasLib.Geometry.Convex.Cone.Hull
import ReasLib.Analysis.Convex.Compactness
import ReasLib.Analysis.Convex.RecessionCone.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closedness of vertical cones

The vertical cone of a nonempty, closed, bounded constraint set is closed when
the constraints exclude zero and the feasible set is nonempty and full-dimensional.
The proof uses an interior feasible point to exclude zero from the convex hull of
the augmented generators, then appends the height coordinate to apply a
finite-dimensional cone-hull closedness result.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
-/

public section

open scoped Pointwise
open Topology

/-- If the constraints exclude zero and the feasible set has interior, the augmented convex hull excludes zero. -/
lemma zero_not_mem_conv_adjoinVertical_of_interior {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real)))
    (hSstar0 : (0 : (Fin n → Real) × Real) ∉ Sstar)
    (hxbar : ∃ xbar, xbar ∈ interior (intersectionOfHalfspaces (n := n) Sstar)) :
    (0 : (Fin n → Real) × Real) ∉ convexHull ℝ (adjoinVertical (n := n) Sstar) := by
  classical
  rcases hxbar with ⟨xbar, hxbar⟩
  let D : Set ((Fin n → Real) × Real) := adjoinVertical (n := n) Sstar
  let U : Set ((Fin n → Real) × Real) := {q | dotProduct xbar q.1 - q.2 < 0}
  have hsubset : D ⊆ U := by
    intro q hq
    have hq' : q = verticalVector n ∨ q ∈ Sstar := by
      simpa [D, adjoinVertical, Set.mem_union, Set.mem_singleton_iff, or_comm] using hq
    rcases hq' with hqV | hqS
    ·
      simp [U, hqV, verticalVector]
    ·
      have hstrict :
          dotProduct xbar q.1 < q.2 :=
        strict_dot_lt_of_mem_interior_intersectionOfHalfspaces (n := n) (Sstar := Sstar) hC_ne
          hxbar hSstar0 q hqS
      have : dotProduct xbar q.1 - q.2 < 0 := by linarith
      simpa [U] using this
  have hlin :
      IsLinearMap Real (fun q : (Fin n → Real) × Real => dotProduct xbar q.1 - q.2) := by
    refine ⟨?_, ?_⟩
    · intro q r
      simp [sub_eq_add_neg]
      ring
    · intro a q
      simp [smul_eq_mul, sub_eq_add_neg, mul_add]
  have hconvU : Convex Real U := by
    simpa [U] using (convex_halfSpace_lt (f := fun q : (Fin n → Real) × Real =>
      dotProduct xbar q.1 - q.2) hlin 0)
  have hconv : convexHull ℝ D ⊆ U := by
    simpa [D] using (convexHull_min hsubset hconvU)
  intro hmem
  have hmem' : (0 : (Fin n → Real) × Real) ∈ U := hconv hmem
  simp [U] at hmem'

/-- Appending the height coordinate sends the vertical cone to the origin-adjoined cone hull of the
transported augmented generators, equivalently of their convex hull. -/
lemma image_coneK_eq_insert_zero_hull {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real)) :
    let e : ((Fin n → Real) × Real) ≃ₗ[ℝ] (Fin (n + 1) → Real) :=
      prodLinearEquiv_append_coord (n := n)
    let T : Set (Fin (n + 1) → Real) := e '' adjoinVertical (n := n) Sstar
    e '' (coneK (n := n) Sstar) = insert 0 (ConvexCone.hull ℝ (convexHull ℝ T) : Set _) := by
  classical
  intro e T
  have himage :
      e '' (coneK (n := n) Sstar) =
        insert (0 : Fin (n + 1) → Real)
          (e '' (ConvexCone.hull Real (adjoinVertical (n := n) Sstar) :
            Set ((Fin n → Real) × Real))) := by
    change e '' (insert (0 : (Fin n → Real) × Real)
      (ConvexCone.hull Real (adjoinVertical (n := n) Sstar) : Set _)) = _
    rw [Set.image_insert_eq, map_zero]
  have hcone :
      e '' (ConvexCone.hull Real (adjoinVertical (n := n) Sstar) :
        Set ((Fin n → Real) × Real)) =
        (ConvexCone.hull Real T : Set (Fin (n + 1) → Real)) := by
    simpa [T] using
      (convexCone_hull_image_linearEquiv (e := e) (D := adjoinVertical (n := n) Sstar))
  have hcone' :
      (ConvexCone.hull Real T : Set (Fin (n + 1) → Real)) =
        (ConvexCone.hull Real (convexHull ℝ T) : Set (Fin (n + 1) → Real)) := by
    simpa using (ConvexCone.hull_convexHull (D := T)).symm
  calc
    e '' (coneK (n := n) Sstar) =
        insert (0 : Fin (n + 1) → Real)
          (ConvexCone.hull Real T : Set (Fin (n + 1) → Real)) := by
        simpa [hcone] using himage
    _ =
        insert (0 : Fin (n + 1) → Real)
          (ConvexCone.hull Real (convexHull ℝ T) : Set (Fin (n + 1) → Real)) := by
        simp [hcone']

/-- The vertical cone is closed for a nonempty closed bounded constraint set avoiding zero
whose feasible intersection is nonempty and full-dimensional. -/
lemma isClosed_coneK_of_closed_bounded_full_dim {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real)) (hSstar_ne : Sstar.Nonempty)
    (hSstar_closed : IsClosed Sstar) (hSstar_bdd : Bornology.IsBounded Sstar)
    (hSstar0 : (0 : (Fin n → Real) × Real) ∉ Sstar)
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real)))
    (hC_dim :
      Module.finrank Real
          (affineSpan Real (intersectionOfHalfspaces (n := n) Sstar)).direction = n) :
    IsClosed (coneK (n := n) Sstar) := by
  classical
  let e : ((Fin n → Real) × Real) ≃ₗ[ℝ] (Fin (n + 1) → Real) :=
    prodLinearEquiv_append_coord (n := n)
  let eCL : ((Fin n → Real) × Real) ≃L[ℝ] (Fin (n + 1) → Real) :=
    e.toContinuousLinearEquiv
  let D : Set ((Fin n → Real) × Real) := adjoinVertical (n := n) Sstar
  let T : Set (Fin (n + 1) → Real) := eCL '' D
  let C : Set (Fin (n + 1) → Real) := convexHull ℝ T
  have hD_closed : IsClosed D := by
    have hvert_closed :
        IsClosed ({verticalVector n} : Set ((Fin n → Real) × Real)) := isClosed_singleton
    simpa [D, adjoinVertical] using hSstar_closed.union hvert_closed
  have hD_bdd : Bornology.IsBounded D := by
    have hvert_bdd :
        Bornology.IsBounded ({verticalVector n} : Set ((Fin n → Real) × Real)) := by
      simp [Bornology.isBounded_singleton]
    have hunion : Bornology.IsBounded (Sstar ∪ {verticalVector n}) :=
      (Bornology.isBounded_union).2 ⟨hSstar_bdd, hvert_bdd⟩
    simpa [D, adjoinVertical] using hunion
  have hT_closed : IsClosed T := by
    have himage :
        eCL '' D = eCL.symm ⁻¹' D := by
      simpa using (ContinuousLinearEquiv.image_eq_preimage_symm (e := eCL) (s := D))
    have hpre : IsClosed (eCL.symm ⁻¹' D) := hD_closed.preimage eCL.symm.continuous
    have hclosed' : IsClosed (eCL '' D) := by
      simpa [himage] using hpre
    simpa [T] using hclosed'
  have hT_bdd : Bornology.IsBounded T := by
    simpa [T] using (eCL.lipschitzWith.isBounded_image hD_bdd)
  have hT_ne : T.Nonempty := by
    rcases hSstar_ne with ⟨p, hp⟩
    refine ⟨eCL p, ?_⟩
    exact ⟨p, by simp [D, adjoinVertical, hp], rfl⟩
  have hCne : C.Nonempty := by
    rcases hT_ne with ⟨t, ht⟩
    exact ⟨t, (subset_convexHull (𝕜 := Real) (s := T)) ht⟩
  have hC_conv : Convex Real C := by
    simpa [C] using (convex_convexHull (𝕜 := Real) (s := T))
  have hC_closed_bdd : IsClosed C ∧ Bornology.IsBounded C := by
    simpa [C] using
      (ReasLib.Analysis.Convex.isClosed_bounded_convexHull (S := T) hT_closed
        hT_bdd)
  have hC_closed : IsClosed C := hC_closed_bdd.1
  have hC_bdd : Bornology.IsBounded C := hC_closed_bdd.2
  have hxbar :
      ∃ xbar, xbar ∈ interior (intersectionOfHalfspaces (n := n) Sstar) :=
    exists_mem_interior_intersectionOfHalfspaces_of_full_dim (n := n) (Sstar := Sstar) hC_ne
      hC_dim
  have hzero_not :
      (0 : (Fin n → Real) × Real) ∉ convexHull ℝ D := by
    simpa [D] using
      zero_not_mem_conv_adjoinVertical_of_interior (n := n) (Sstar := Sstar) hC_ne hSstar0 hxbar
  have hzero_not_T : (0 : Fin (n + 1) → Real) ∉ convexHull ℝ T := by
    intro h0
    have himage :
        e '' convexHull ℝ D = convexHull ℝ T := by
      simpa [T] using! (LinearMap.image_convexHull (f := e.toLinearMap) (s := D))
    have h0' : (0 : Fin (n + 1) → Real) ∈ e '' convexHull ℝ D := by
      simpa [himage] using h0
    rcases h0' with ⟨x, hx, hx0⟩
    have hx0' : x = 0 := by
      apply e.injective
      simpa using hx0
    have : (0 : (Fin n → Real) × Real) ∈ convexHull ℝ D := by
      simpa [hx0'] using hx
    exact hzero_not this
  have hC0 : (0 : Fin (n + 1) → Real) ∉ C := by
    simpa [C] using hzero_not_T
  let K : Set (Fin (n + 1) → Real) := insert 0 (ConvexCone.hull ℝ C : Set _)
  have hclosedK : IsClosed K :=
    closed_convexConeGenerated_of_bounded hCne hC_closed hC_bdd hC_conv hC0
  have himage : e '' (coneK (n := n) Sstar) = K := by
    simpa [K, C, T, D] using!
      (image_coneK_eq_insert_zero_hull (n := n) (Sstar := Sstar))
  have hpreimage : (fun x => e x) ⁻¹' K = coneK (n := n) Sstar := by
    rw [← himage, Set.preimage_image_eq _ e.injective]
  rw [← hpreimage]
  exact hclosedK.preimage eCL.continuous
