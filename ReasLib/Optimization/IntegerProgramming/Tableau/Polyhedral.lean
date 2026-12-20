/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl
public import ReasLib.Geometry.Convex.Conic
public import ReasLib.LinearAlgebra.FiniteCoordinate
public import ReasLib.Optimization.IntegerProgramming.Tableau
public import Mathlib.Data.Fintype.Sum
public import ReasLib.Analysis.Convex.RecessionCone.Set
import ReasLib.Geometry.Convex.Cone.Hull
import Mathlib.Tactic.Abel

/-!
# Polyhedrality of tableau relaxations

The real tableau relaxation imposes the tableau equations and nonnegativity of
the nonbasic variables. In finite coordinates it is the sum of a singleton and
the cone of nonnegative combinations of the tableau rays, so Minkowski–Weyl gives
polyhedrality. Each tableau ray is a recession direction of the original
relaxation.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.1.
-/

public section

open scoped BigOperators Pointwise

namespace ReasLib.Tableau

variable {B N : Type} [Fintype N] [Fintype B]

/-- Reindexing the image rays by `Fintype.equivFin` does not change the cone
membership criterion, so cone membership can be read with `N`-indexed coefficients. -/
theorem mem_reindexed_rayCone_iff
    (abar : B → N → ℝ)
    (y : Fin (Fintype.card (Sum B N)) → ℝ) :
    y ∈ Conic.finitelyGeneratedCone (R := ℝ)
          (fun k : Fin (Fintype.card N) ↦
            finCoordinateEquiv (ray abar ((Fintype.equivFin N).symm k))) ↔
      ∃ μ : N → ℝ, (∀ j : N, 0 ≤ μ j) ∧
        y = ∑ j : N, μ j • finCoordinateEquiv (ray abar j) := by
  let imageRay : N → Fin (Fintype.card (Sum B N)) → ℝ := fun j ↦
    finCoordinateEquiv (ray abar j)
  let reindexedRay : Fin (Fintype.card N) → Fin (Fintype.card (Sum B N)) → ℝ := fun k ↦
    imageRay ((Fintype.equivFin N).symm k)
  let e : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
  constructor
  · intro hy
    rcases (PointedCone.mem_hull_range_iff_exists_nonneg_sum (rays := reindexedRay) (y := y)).1 hy with
      ⟨ν, hν, hyrepr⟩
    refine ⟨fun j ↦ ν (e j), ?_, ?_⟩
    · intro j
      exact hν (e j)
    · calc
        y = ∑ k : Fin (Fintype.card N), ν k • reindexedRay k := hyrepr
        _ = ∑ j : N, ν (e j) • reindexedRay (e j) := by
              symm
              simpa using e.sum_comp (fun k : Fin (Fintype.card N) ↦ ν k • reindexedRay k)
        _ = ∑ j : N, (ν (e j)) • finCoordinateEquiv (ray abar j) := by
              simp [reindexedRay, imageRay, e]
  · rintro ⟨μ, hμ, hyrepr⟩
    refine (PointedCone.mem_hull_range_iff_exists_nonneg_sum (rays := reindexedRay) (y := y)).2 ?_
    refine ⟨fun k ↦ μ (e.symm k), ?_, ?_⟩
    · intro k
      exact hμ (e.symm k)
    · calc
        y = ∑ j : N, μ j • finCoordinateEquiv (ray abar j) := hyrepr
        _ = ∑ j : N, μ j • reindexedRay (e j) := by
              simp [reindexedRay, imageRay, e]
        _ = ∑ k : Fin (Fintype.card N), μ (e.symm k) • reindexedRay k := by
              simpa using (e.symm.sum_comp (fun j : N ↦ μ j • reindexedRay (e j))).symm

/-- The canonical `Fin`-coordinate view of the tableau relaxation `P(B)` is a
polyhedron. -/
theorem is_polyhedron_finCoordinateSet_relaxation
    (abar : B → N → ℝ)
    (bbar : B → ℝ) :
    is_polyhedron (finCoordinateSet (relaxation abar bbar)) := by
  let apex : Fin (Fintype.card (Sum B N)) → ℝ := finCoordinateEquiv (basePoint bbar)
  let rays : Fin (Fintype.card N) → Fin (Fintype.card (Sum B N)) → ℝ := fun k ↦
    finCoordinateEquiv (ray abar ((Fintype.equivFin N).symm k))
  have hapexPolytope :
      ({apex} : Set (Fin (Fintype.card (Sum B N)) → ℝ)).IsPolytope ℝ := by
    -- A singleton is the convex hull of its unique point.
    refine ⟨{apex}, Set.finite_singleton apex, ?_⟩
    simp [convexHull_singleton]
  -- Apply Minkowski-Weyl after identifying the coordinate image with a singleton translated by
  -- the cone spanned by the image rays.
  refine (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).2 ?_
  refine ⟨{apex}, hapexPolytope, Fintype.card N, rays, ?_⟩
  ext x
  constructor
  · intro hx
    rw [mem_finCoordinateSet_iff,
      mem_relaxation_iff_exists_nonneg_rayCombination] at hx
    rcases hx with ⟨μ, hμ, hrepr⟩
    have himage :
        x = apex + ∑ j : N, μ j • finCoordinateEquiv (ray abar j) := by
      -- Apply the coordinate equivalence once to the source-side apex-plus-rays description.
      calc
        x = finCoordinateEquiv (finCoordinateEquiv.symm x) := by
              simpa using (finCoordinateEquiv.apply_symm_apply x).symm
        _ = finCoordinateEquiv (basePoint bbar + ∑ j : N, μ j • ray abar j) := by
              exact congrArg finCoordinateEquiv hrepr
        _ = apex + ∑ j : N, μ j • finCoordinateEquiv (ray abar j) := by
              rw [map_add, map_sum]
              simp only [map_smul, apex]
    have hcone :
        (∑ j : N, μ j • finCoordinateEquiv (ray abar j)) ∈
          Conic.finitelyGeneratedCone (R := ℝ) rays := by
      -- Reindex the `N`-indexed coefficients through `equivFin` once.
      exact
        (mem_reindexed_rayCone_iff (abar := abar)
          (y := ∑ j : N, μ j • finCoordinateEquiv (ray abar j))).2
          ⟨μ, hμ, rfl⟩
    exact ⟨apex, Set.mem_singleton apex, _, hcone, himage.symm⟩
  · rintro ⟨z, hz, y, hy, hxy⟩
    have hz' : z = apex := Set.mem_singleton_iff.mp hz
    rcases (mem_reindexed_rayCone_iff (abar := abar) (y := y)).1
        hy with ⟨μ, hμ, hyrepr⟩
    rw [mem_finCoordinateSet_iff,
      mem_relaxation_iff_exists_nonneg_rayCombination]
    refine ⟨μ, hμ, ?_⟩
    -- Pull the singleton-plus-cone decomposition back through `finCoordinateEquiv`.
    exact finCoordinateEquiv.injective <| by
      calc
        finCoordinateEquiv (finCoordinateEquiv.symm x) = x := by
              simpa using finCoordinateEquiv.apply_symm_apply x
        _ = z + y := hxy.symm
        _ = apex + y := by simp [hz']
        _ = finCoordinateEquiv (basePoint bbar) +
              ∑ j : N, μ j • finCoordinateEquiv (ray abar j) := by
                simp [apex, hyrepr]
        _ = finCoordinateEquiv
              (basePoint bbar + ∑ j : N, μ j • ray abar j) := by
                symm
                rw [map_add, map_sum]
                simp_rw [map_smul]

omit [Fintype B] in
/-- Every tableau ray is a recession direction of the real tableau relaxation. -/
theorem ray_mem_recessionCone_relaxation
    (abar : B → N → ℝ)
    (bbar : B → ℝ)
    (j : N) :
    ray abar j ∈ recessionCone ℝ (relaxation abar bbar) := by
  classical
  rw [mem_recessionCone_iff]
  intro x hx a ha
  rcases
      (mem_relaxation_iff_exists_nonneg_rayCombination abar bbar x).1 hx with
    ⟨μ, hμ, rfl⟩
  -- Increase only the `j`-th nonbasic coefficient in the apex-plus-rays normal form.
  refine (mem_relaxation_iff_exists_nonneg_rayCombination abar bbar _).2 ?_
  refine ⟨Function.update μ j (μ j + a), ?_, ?_⟩
  · intro k
    by_cases hk : k = j
    · subst hk
      simpa [Function.update] using add_nonneg (hμ k) ha
    · simp [Function.update, hk, hμ k]
  · have hupdate :
        ∑ k : N, Function.update μ j (μ j + a) k • ray abar k =
          ∑ k : N, μ k • ray abar k + a • ray abar j := by
      have hpointwise :
          (fun k : N ↦ Function.update μ j (μ j + a) k • ray abar k) =
            Function.update (fun k : N ↦ μ k • ray abar k) j
              ((μ j + a) • ray abar j) := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp [Function.update]
        · simp [Function.update, hk]
      rw [hpointwise, Finset.sum_update_of_mem (s := Finset.univ) (by simp)]
      have hsplit :
          ((μ j + a) • ray abar j) +
              ∑ k ∈ Finset.univ \ ({j} : Finset N), μ k • ray abar k =
            ∑ k : N, μ k • ray abar k + a • ray abar j := by
        have hsumμ :
            ∑ k : N, μ k • ray abar k =
              μ j • ray abar j +
                ∑ k ∈ Finset.univ \ ({j} : Finset N), μ k • ray abar k := by
          rw [show Finset.univ \ ({j} : Finset N) = Finset.univ.erase j by
              ext k
              simp]
          simpa only [add_comm] using
            ((Finset.sum_erase_add
              (s := Finset.univ)
              (f := fun k : N ↦ μ k • ray abar k)
              (Finset.mem_univ j))).symm
        rw [add_smul]
        calc
          μ j • ray abar j + a • ray abar j +
              ∑ k ∈ Finset.univ \ ({j} : Finset N), μ k • ray abar k
              = μ j • ray abar j +
                  ∑ k ∈ Finset.univ \ ({j} : Finset N), μ k • ray abar k +
                  a • ray abar j := by
                    abel
          _ = ∑ k : N, μ k • ray abar k + a • ray abar j := by
                rw [← hsumμ]
      exact hsplit
    -- Repack the updated coefficient vector as the old feasible point translated by `a • ray_j`.
    rw [hupdate]
    abel

end ReasLib.Tableau
