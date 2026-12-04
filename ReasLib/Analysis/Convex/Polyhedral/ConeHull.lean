module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Analysis.Convex.RecessionCone.Basic
import ReasLib.Analysis.Convex.MixedHull.FiniteGeneration
import ReasLib.Analysis.Convex.Polyhedral.FiniteGeneration
import ReasLib.Analysis.Convex.RecessionCone.Hull
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates
import ReasLib.Geometry.Convex.Cone.Closed

public section

open scoped Pointwise
open Topology

/-- Transporting the recession cone to and from Euclidean coordinates gives the
recession cone in the original coordinates. -/
private theorem rayRecessionCone_euclideanSpace_roundtrip
    {n : ℕ} {C : Set (Fin n → ℝ)} :
    let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)
    Set.image e (Set.rayRecessionCone ℝ (Set.image e.symm C)) = Set.rayRecessionCone ℝ C := by
  intro e
  have hrec :
      Set.rayRecessionCone ℝ (Set.image e.symm C) =
        Set.image e.symm (Set.rayRecessionCone ℝ C) := by
    simpa using Set.rayRecessionCone_image_linearEquiv e.symm.toLinearEquiv C
  rw [hrec]
  simp [Set.image_image]

/-- The closure of the origin-adjoined convex-cone hull of a nonempty polyhedral
convex set is polyhedral, is stable under positive scaling, and is the union of
all strictly positive dilates of the set with its recession cone. -/
theorem IsPolyhedralConvexSet.closure_coneHull_eq_union_recession
    (n : ℕ) (C : Set (Fin n → ℝ)) :
    C.Nonempty →
    IsPolyhedralConvexSet n C →
      IsPolyhedralConvexSet n (closure (insert 0 (ConvexCone.hull ℝ C : Set (Fin n → ℝ)))) ∧
        IsConeSet n (closure (insert 0 (ConvexCone.hull ℝ C : Set (Fin n → ℝ)))) ∧
        closure (insert 0 (ConvexCone.hull ℝ C : Set (Fin n → ℝ))) =
          (⋃ t : {t : ℝ // 0 < t}, (t : ℝ) • C) ∪ Set.rayRecessionCone ℝ C := by
  intro hCne hCpoly
  let K : Set (Fin n → ℝ) := insert 0 (ConvexCone.hull ℝ C : Set _)
  change IsPolyhedralConvexSet n (closure K) ∧ IsConeSet n (closure K) ∧ _
  have hclosure : closure K = closure (ConvexCone.hull ℝ C : Set (Fin n → ℝ)) :=
    ConvexCone.closure_insert_zero_hull hCne
  refine ⟨hclosure.symm ▸ hCpoly.closure_convexConeHull hCne, ?_, ?_⟩
  · rw [hclosure, ← ConvexCone.coe_closure]
    intro x hx t ht
    exact (ConvexCone.hull ℝ C).closure.smul_mem ht hx
  · have hpos : (⋃ (t : ℝ), ⋃ (_ : 0 < t), t • C) =
        ⋃ t : {t : ℝ // 0 < t}, (t : ℝ) • C :=
      (Set.iUnion_subtype (fun t : ℝ => 0 < t) (fun t => (t : ℝ) • C)).symm
    by_cases hC0 : (0 : Fin n → ℝ) ∈ C
    · obtain ⟨S₀, S₁, hS₀fin, hS₁fin, hCeq⟩ := hCpoly.isFinitelyGenerated
      have hK_eq_cone : K = cone n (S₀ ∪ S₁) :=
        coneHull_mixedConvexHull_eq_cone_of_zero_mem hCeq hS₀fin hS₁fin hC0
      have hKclosed : IsClosed K :=
        hK_eq_cone.symm ▸ isClosed_coordinateCone_of_finite (hS₀fin.union hS₁fin)
      have hC_subset_K : C ⊆ K := fun _ hx =>
        Set.mem_insert_of_mem _ (ConvexCone.subset_hull hx)
      have hrec_subset_K : Set.rayRecessionCone ℝ C ⊆ K :=
        (Set.rayRecessionCone_subset_of_zero_mem hC0).trans hC_subset_K
      have hK_union : K ∪ Set.rayRecessionCone ℝ C =
          (⋃ (t : ℝ), ⋃ (_ : 0 < t), t • C) ∪ Set.rayRecessionCone ℝ C :=
        convexConeGenerated_union_recession_eq_iUnion_pos hCpoly.convex
          (recC := Set.rayRecessionCone ℝ C) Set.zero_mem_rayRecessionCone
      calc
        closure K = K := hKclosed.closure_eq
        _ = K ∪ Set.rayRecessionCone ℝ C := (Set.union_eq_left.mpr hrec_subset_K).symm
        _ = (⋃ (t : ℝ), ⋃ (_ : 0 < t), t • C) ∪ Set.rayRecessionCone ℝ C := hK_union
        _ = _ := by rw [hpos]
    · let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)
      let C' : Set (EuclideanSpace ℝ (Fin n)) := Set.image e.symm C
      let recC : Set (Fin n → ℝ) := Set.image e (Set.rayRecessionCone ℝ C')
      have hcore :
          closure K = K ∪ recC ∧
            K ∪ recC = (⋃ (t : ℝ), ⋃ (_ : 0 < t), t • C) ∪ recC :=
        closure_convexConeGenerated_eq_union_recessionCone
          hCne hCpoly.closed_finite_faces.1 hCpoly.convex hC0
      have hrec : recC = Set.rayRecessionCone ℝ C := rayRecessionCone_euclideanSpace_roundtrip
      calc
        closure K = K ∪ recC := hcore.1
        _ = (⋃ (t : ℝ), ⋃ (_ : 0 < t), t • C) ∪ recC := hcore.2
        _ = _ := by rw [hpos, hrec]

/-- If a polyhedral convex set contains the origin, its origin-adjoined
convex-cone hull is polyhedral. -/
theorem IsPolyhedralConvexSet.coneHull_of_zero_mem
    (n : ℕ) (C : Set (Fin n → ℝ)) :
    IsPolyhedralConvexSet n C →
      (0 : Fin n → ℝ) ∈ C →
        IsPolyhedralConvexSet n (insert 0 (ConvexCone.hull ℝ C : Set (Fin n → ℝ))) := by
  intro hCpoly hC0
  obtain ⟨S₀, S₁, hS₀fin, hS₁fin, hCeq⟩ := hCpoly.isFinitelyGenerated
  rw [coneHull_mixedConvexHull_eq_cone_of_zero_mem hCeq hS₀fin hS₁fin hC0]
  exact isPolyhedralConvexSet_cone (hS₀fin.union hS₁fin)
