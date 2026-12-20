/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Homogenization.ExposedFace
public import ReasLib.Analysis.Convex.Polytope
public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lovász–Schrijver relaxations of exposed faces

For an exposed face of a convex set, the linear Lovász–Schrijver relaxation of
the face equals the intersection of the ambient relaxation with that face.
If the first column of a matrix witness satisfies the exposing equality, each
column and its complement also satisfy the homogenized equality. This makes the
same matrix admissible for the face.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.6.
-/

public section

open scoped Matrix LovaszSchrijverNotation

namespace LovaszSchrijver

variable {n : ℕ}

/-- A Lovász–Schrijver matrix for `P` is admissible for the nonempty equality face
`face_set P c δ` of a valid inequality when its first column is the homogenized lift of
a point in that face. -/
lemma isMatrix_face_set
    {P : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    {δ : ℝ}
    {x : Fin n → ℝ}
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvalid : is_valid_inequality P c δ)
    (hface_nonempty : (face_set P c δ).Nonempty)
    (hx : x ∈ face_set P c δ)
    (hY : IsLovaszSchrijverMatrix P Y)
    (hcol : Y *ᵥ Pi.single 0 1 = homogenized_point x) :
    IsLovaszSchrijverMatrix (face_set P c δ) Y := by
  rw [isLovaszSchrijverMatrix_iff] at hY ⊢
  rcases hY with ⟨hSymm, h0, hrest, hdiag⟩
  rcases mem_face_set_iff.mp hx with ⟨-, hx_eq⟩
  let phi : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ c ⬝ᵥ (fun j ↦ y j.succ) - δ * y 0
  have phi_add :
      ∀ y z : Fin (n + 1) → ℝ, phi (y + z) = phi y + phi z := by
    intro y z
    dsimp [phi]
    simp [dotProduct, Finset.sum_add_distrib, mul_add, sub_eq_add_neg]
    ring
  refine ⟨hSymm, ?_, ?_, hdiag⟩
  · -- The first column is exactly the homogenized point of a face point.
    rw [hcol]
    exact homogenized_point_mem_homogenized_cone (face_set P c δ) <|
      subset_convexHull ℝ (face_set P c δ) hx
  · intro i
    rcases hrest i with ⟨hi, hdiff⟩
    let yi : Fin (n + 1) → ℝ := Y *ᵥ Pi.single i.succ 1
    let ydi : Fin (n + 1) → ℝ := Y *ᵥ (Pi.single 0 1 - Pi.single i.succ 1)
    have hphi_col0 : phi (Y *ᵥ Pi.single 0 1) = 0 := by
      -- The first column already satisfies the exposing equality because `x ∈ face_set P c δ`.
      rw [hcol]
      have htail_col0 : c ⬝ᵥ (fun j ↦ homogenized_point x j.succ) = δ := by
        simpa [homogenized_point] using hx_eq
      dsimp [phi]
      rw [htail_col0]
      simp [homogenized_point]
    have hphi_yi_nonpos : phi yi ≤ 0 := by
      -- Apply the exposing inequality to the ambient cone witness for the `i`th split column.
      dsimp [phi, yi]
      linarith [dotProduct_tail_le_of_mem_homogenizedCone hvalid hi]
    have hphi_ydi_nonpos : phi ydi ≤ 0 := by
      -- The difference column satisfies the same ambient cone inequality.
      dsimp [phi, ydi]
      linarith [dotProduct_tail_le_of_mem_homogenizedCone hvalid hdiff]
    have hy_sum : yi + ydi = Y *ᵥ Pi.single 0 1 := by
      -- The split columns decompose the first column by linearity of `mulVec`.
      calc
        yi + ydi =
            Y *ᵥ Pi.single i.succ 1 + (Y *ᵥ Pi.single 0 1 - Y *ᵥ Pi.single i.succ 1) := by
          simp [yi, ydi, Matrix.mulVec_sub]
        _ = Y *ᵥ Pi.single 0 1 := by
          ext j
          have hcoord :
              (Y *ᵥ Pi.single i.succ 1) j +
                  ((Y *ᵥ Pi.single 0 1) j - (Y *ᵥ Pi.single i.succ 1) j) =
                (Y *ᵥ Pi.single 0 1) j := by
            ring
          exact hcoord
    have hphi_sum : phi yi + phi ydi = 0 := by
      -- The exposing functional is additive across the column decomposition.
      calc
        phi yi + phi ydi = phi (yi + ydi) := by
          symm
          exact phi_add yi ydi
        _ = phi (Y *ᵥ Pi.single 0 1) := by rw [hy_sum]
        _ = 0 := hphi_col0
    have hphi_yi_zero : phi yi = 0 := by
      linarith
    have hphi_ydi_zero : phi ydi = 0 := by
      linarith
    refine ⟨?_, ?_⟩
    · -- Tightness of the exposing inequality upgrades the ambient witness to the face witness.
      exact mem_homogenizedCone_face_set_of_eq hvalid hface_nonempty hi <| by
        dsimp [phi, yi] at hphi_yi_zero
        linarith
    · -- The same tightness argument applies to the complementary split column.
      exact mem_homogenizedCone_face_set_of_eq hvalid hface_nonempty hdiff <| by
        dsimp [phi, ydi] at hphi_ydi_zero
        linarith

/-- The linear Lovász–Schrijver relaxation of an exposed subset `F` of a convex set
`P` is the intersection of the relaxation of `P` with `F`. -/
theorem N_exposedFace_eq_inter
    (P F : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P)
    (hF_face : IsExposed ℝ P F) :
    N(F) = N(P) ∩ F := by
  have hF_convex : Convex ℝ F := hF_face.convex hP_convex
  by_cases hF_empty : F = ∅
  · -- If the face is empty, both sides are empty because `N(∅) ⊆ ∅`.
    have hN_empty : N((∅ : Set (Fin n → ℝ))) = ∅ := by
      ext x
      constructor
      · intro hx
        exact (lovasz_schrijver_N_subset (∅ : Set (Fin n → ℝ)) convex_empty hx)
      · intro hx
        simp at hx
    rw [hF_empty, hN_empty]
    simp
  · have hF_nonempty : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hF_empty
    obtain ⟨c, δ, hvalid, hF_eq⟩ := hF_face.exists_eq_face_set_of_nonempty hF_nonempty
    have hface_nonempty : (face_set P c δ).Nonempty := by
      simpa [hF_eq] using hF_nonempty
    ext x
    constructor
    · intro hx
      -- The forward inclusion is abstract: `N` is monotone and remains inside a convex set.
      refine ⟨lovasz_schrijver_N_mono hF_face.subset hx, ?_⟩
      exact lovasz_schrijver_N_subset F hF_convex hx
    · intro hx
      -- Rewrite the exposed face as a concrete equality face and upgrade the ambient witness.
      rw [hF_eq] at hx ⊢
      rcases hx with ⟨hxN, hxFace⟩
      rw [mem_lovasz_schrijver_N_iff] at hxN ⊢
      rcases hxN with ⟨Y, hY, hcol⟩
      exact ⟨Y, isMatrix_face_set hvalid hface_nonempty hxFace hY hcol, hcol⟩

/-- For a polytope `P` contained in the unit box and an exposed subset `F` of `P`,
the linear Lovász–Schrijver relaxation satisfies `N(F) = N(P) ∩ F`. -/
theorem N_exposedFace_eq_inter_of_isPolytope
    (P F : Set (Fin n → ℝ))
    (hP_polytope : P.IsPolytope ℝ)
    (hP_box : P ⊆ prefix_unit_box (Nat.le_refl n))
    (hF_face : IsExposed ℝ P F) :
    N(F) = N(P) ∩ F := by
  have hP_convex : Convex ℝ P := by
    -- A polytope is a convex hull of finitely many points, hence convex.
    rcases hP_polytope with ⟨V, -, rfl⟩
    exact convex_convexHull ℝ V
  exact N_exposedFace_eq_inter P F hP_convex hF_face

end LovaszSchrijver
