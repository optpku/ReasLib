/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.CoordinateAdjoint
public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Bifunction.Sections
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Domains of coordinate adjoints

The signed dot-product equivalence identifies coordinate vectors with algebraic dual
vectors. For proper convex bifunctions, this identification expresses the
bottom-excluding domain of the coordinate adjoint and the domain of the inverse
coordinate adjoint as preimages of their evaluation-pairing counterparts, or
equivalently as images under the inverse identification.

Fullness of either domain transfers in both directions. If both domains are full,
their intrinsic interiors intersect in the shared coordinate space.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

/-- The bottom-excluding domain of the coordinate adjoint is the pullback of the
bottom-excluding domain of the evaluation-pairing adjoint along the signed dot product. -/
theorem coordinateAdjoint_domBot_eq_preimage
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (hF_properConvex : ProperConvexBifunction F.toFun) :
    bifunctionDomBot (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩) =
      {xStarVec : Fin n → ℝ |
        dotProductEquiv ℝ (Fin n) (-xStarVec) ∈
          bifunctionDomBot (bifunctionAdjoint F.toFun)} := by
  ext xStarVec
  constructor
  · intro hxStarVec
    rcases hxStarVec with ⟨uStarVec, huStarVec⟩
    -- Map the witness in the second variable to the algebraic dual.
    refine ⟨dotProductEquiv ℝ (Fin m) (-uStarVec), ?_⟩
    simpa [adjointOfConvex_eq_signedDual
      hF_properConvex.1] using huStarVec
  · intro hxStar
    rcases hxStar with ⟨uStar, huStar⟩
    -- Pull the `Module.Dual` witness back to coordinates using the inverse `dotProductEquiv`.
    refine ⟨-((dotProductEquiv ℝ (Fin m)).symm uStar), ?_⟩
    simpa [adjointOfConvex_eq_signedDual
      hF_properConvex.1] using huStar

/-- The bottom-excluding domain of the coordinate adjoint is the image of the corresponding
algebraic-dual domain under the signed inverse dot-product identification. -/
theorem coordinateAdjoint_domBot_eq_image
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (hF_properConvex : ProperConvexBifunction F.toFun) :
    bifunctionDomBot (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩) =
      (fun xStar : Module.Dual ℝ (Fin n → ℝ) =>
        -((dotProductEquiv ℝ (Fin n)).symm xStar)) ''
        bifunctionDomBot (bifunctionAdjoint F.toFun) := by
  rw [coordinateAdjoint_domBot_eq_preimage
    (F := F) (hF_properConvex := hF_properConvex)]
  ext xStarVec
  constructor
  · intro hxStarVec
    refine ⟨dotProductEquiv ℝ (Fin n) (-xStarVec), hxStarVec, ?_⟩
    ext i
    simp
  · rintro ⟨xStar, hxStar, rfl⟩
    simpa [dotProductEquiv_apply_apply] using hxStar

/-- The domain of the inverse coordinate adjoint is the pullback of the inverse
evaluation-pairing adjoint domain along the signed dot product. -/
theorem coordinateAdjointInverse_dom_eq_preimage
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (hG_properConvex : ProperConvexBifunction G.toFun) :
    bifunctionDom (bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩)) =
      {xStarVec : Fin n → ℝ |
        dotProductEquiv ℝ (Fin n) (-xStarVec) ∈
          bifunctionDom (bifunctionInverse (bifunctionAdjoint G.toFun))} := by
  rw [dom_inverse, dom_inverse]
  ext x
  change (∃ y, adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩ y x ≠ ⊥) ↔
    ∃ yStar, bifunctionAdjoint G.toFun yStar (dotProductEquiv ℝ (Fin n) (-x)) ≠ ⊥
  simp only [adjointOfConvex_eq_signedDual hG_properConvex.1]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨dotProductEquiv ℝ (Fin p) (-y), hy⟩
  · rintro ⟨yStar, hyStar⟩
    exact ⟨-((dotProductEquiv ℝ (Fin p)).symm yStar), by simpa using hyStar⟩

/-- The domain of the inverse coordinate adjoint is the image of the corresponding
algebraic-dual domain under the signed inverse dot-product identification. -/
theorem coordinateAdjointInverse_dom_eq_image
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (hG_properConvex : ProperConvexBifunction G.toFun) :
    bifunctionDom (bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩)) =
      (fun xStar : Module.Dual ℝ (Fin n → ℝ) =>
        -((dotProductEquiv ℝ (Fin n)).symm xStar)) ''
        bifunctionDom (bifunctionInverse (bifunctionAdjoint G.toFun)) := by
  rw [coordinateAdjointInverse_dom_eq_preimage
    (G := G) (hG_properConvex := hG_properConvex)]
  ext xStarVec
  constructor
  · intro hxStarVec
    refine ⟨dotProductEquiv ℝ (Fin n) (-xStarVec), hxStarVec, ?_⟩
    ext i
    simp
  · rintro ⟨xStar, hxStar, rfl⟩
    simpa [dotProductEquiv_apply_apply] using hxStar

/-- A full bottom-excluding domain for the evaluation-pairing adjoint implies a full
bottom-excluding domain for the coordinate adjoint. -/
theorem coordinateAdjoint_domBot_full_of_dual
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hLeftFull :
      ∀ xStar : Module.Dual ℝ (Fin n → ℝ),
        xStar ∈ bifunctionDomBot (bifunctionAdjoint F.toFun)) :
    ∀ xStarVec : Fin n → ℝ,
      xStarVec ∈ bifunctionDomBot (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩) := by
  intro xStarVec
  rw [coordinateAdjoint_domBot_eq_preimage
    (F := F) (hF_properConvex := hF_properConvex)]
  exact hLeftFull (dotProductEquiv ℝ (Fin n) (-xStarVec))

/-- A full domain for the inverse evaluation-pairing adjoint implies a full domain for
the inverse coordinate adjoint. -/
theorem coordinateAdjointInverse_dom_full_of_dual
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (hG_properConvex : ProperConvexBifunction G.toFun)
    (hRightFull :
      ∀ xStar : Module.Dual ℝ (Fin n → ℝ),
        xStar ∈ bifunctionDom (bifunctionInverse (bifunctionAdjoint G.toFun))) :
    ∀ xStarVec : Fin n → ℝ,
      xStarVec ∈ bifunctionDom
        (bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩)) := by
  intro xStarVec
  rw [coordinateAdjointInverse_dom_eq_preimage
    (G := G) (hG_properConvex := hG_properConvex)]
  exact hRightFull (dotProductEquiv ℝ (Fin n) (-xStarVec))

/-- A full bottom-excluding domain for the coordinate adjoint implies a full
bottom-excluding domain for the evaluation-pairing adjoint. -/
theorem dualAdjoint_domBot_full_of_coordinate
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hLeftFull :
      ∀ xStarVec : Fin n → ℝ,
        xStarVec ∈ bifunctionDomBot (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩)) :
    ∀ xStar : Module.Dual ℝ (Fin n → ℝ),
      xStar ∈ bifunctionDomBot (bifunctionAdjoint F.toFun) := by
  intro xStar
  have hxVec :
      -((dotProductEquiv ℝ (Fin n)).symm xStar) ∈
        bifunctionDomBot (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩) :=
    hLeftFull (-((dotProductEquiv ℝ (Fin n)).symm xStar))
  rw [coordinateAdjoint_domBot_eq_preimage
    (F := F) (hF_properConvex := hF_properConvex)] at hxVec
  simpa [dotProductEquiv_apply_apply] using hxVec

/-- A full domain for the inverse coordinate adjoint implies a full domain for the
inverse evaluation-pairing adjoint. -/
theorem dualAdjointInverse_dom_full_of_coordinate
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (hG_properConvex : ProperConvexBifunction G.toFun)
    (hRightFull :
      ∀ xStarVec : Fin n → ℝ,
        xStarVec ∈ bifunctionDom
          (bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩))) :
    ∀ xStar : Module.Dual ℝ (Fin n → ℝ),
      xStar ∈ bifunctionDom (bifunctionInverse (bifunctionAdjoint G.toFun)) := by
  intro xStar
  have hxVec :
      -((dotProductEquiv ℝ (Fin n)).symm xStar) ∈
        bifunctionDom
          (bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩)) :=
    hRightFull (-((dotProductEquiv ℝ (Fin n)).symm xStar))
  rw [coordinateAdjointInverse_dom_eq_preimage
    (G := G) (hG_properConvex := hG_properConvex)] at hxVec
  simpa [dotProductEquiv_apply_apply] using hxVec

/-- The bottom-excluding coordinate adjoint domain and the inverse coordinate adjoint
domain have intersecting intrinsic interiors if both domains are full. -/
theorem coordinateAdjoint_ri_inter_nonempty_of_full
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hG_properConvex : ProperConvexBifunction G.toFun)
    (hLeftFull :
      ∀ xStarVec : Fin n → ℝ,
        xStarVec ∈ bifunctionDomBot (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩))
    (hRightFull :
      ∀ xStarVec : Fin n → ℝ,
        xStarVec ∈ bifunctionDom
          (bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩))) :
    (intrinsicInterior ℝ
          (bifunctionDomBot (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩)) ∩
        intrinsicInterior ℝ
          (bifunctionDom
            (bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩)))).Nonempty := by
  have hLeftEqUniv :
      bifunctionDomBot (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩) = Set.univ := by
    ext xStarVec
    constructor
    · intro _
      simp
    · intro _
      exact hLeftFull xStarVec
  have hRightEqUniv :
      bifunctionDom (bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩)) =
        Set.univ := by
    ext xStarVec
    constructor
    · intro _
      simp
    · intro _
      exact hRightFull xStarVec
  refine ⟨0, ?_, ?_⟩
  · rw [hLeftEqUniv]
    exact
      interior_subset_intrinsicInterior
        (s := (Set.univ : Set (Fin n → ℝ))) (by simp [interior_univ])
  · rw [hRightEqUniv]
    exact
      interior_subset_intrinsicInterior
        (s := (Set.univ : Set (Fin n → ℝ))) (by simp [interior_univ])

/-- Fullness of the two corresponding algebraic-dual domains implies that the intrinsic
interiors of the coordinate adjoint and inverse-adjoint domains intersect. -/
theorem coordinateAdjoint_ri_inter_nonempty_of_dual_full
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hG_properConvex : ProperConvexBifunction G.toFun)
    (hLeftFull :
      ∀ xStar : Module.Dual ℝ (Fin n → ℝ),
        xStar ∈ bifunctionDomBot (bifunctionAdjoint F.toFun))
    (hRightFull :
      ∀ xStar : Module.Dual ℝ (Fin n → ℝ),
        xStar ∈ bifunctionDom (bifunctionInverse (bifunctionAdjoint G.toFun))) :
    (intrinsicInterior ℝ
          (bifunctionDomBot (adjointOfConvexBifunction ⟨F.toFun, hF_properConvex.1⟩)) ∩
        intrinsicInterior ℝ
          (bifunctionDom
            (bifunctionInverse (adjointOfConvexBifunction ⟨G.toFun, hG_properConvex.1⟩)))).Nonempty := by
  exact
    coordinateAdjoint_ri_inter_nonempty_of_full
      (F := F) (G := G)
      (hF_properConvex := hF_properConvex) (hG_properConvex := hG_properConvex)
      (hLeftFull :=
        coordinateAdjoint_domBot_full_of_dual
          (F := F) (hF_properConvex := hF_properConvex) hLeftFull)
      (hRightFull :=
        coordinateAdjointInverse_dom_full_of_dual
          (G := G) (hG_properConvex := hG_properConvex) hRightFull)

end Bifunction
