/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Homogenization
public import ReasLib.Optimization.Constraints.ExposedFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.SupportingHyperplane

/-!
# Exposed faces under homogenization

A valid inequality `c · x ≤ δ` on a set induces the homogeneous inequality
`c · tail y ≤ δ * y 0` on its homogenized cone. When the original equality
face is nonempty, every cone point where the lifted inequality is tight
belongs to the homogenized cone of that face. At height zero the cone point is
the origin, which the nonempty face also contributes.
-/

public section

open scoped Matrix

variable {n : ℕ}

/-- A valid inequality `c ⬝ᵥ x ≤ δ` on `P` gives a homogeneous bound on the tail
coordinates of each vector in the homogenized cone of `P`. -/
lemma dotProduct_tail_le_of_mem_homogenizedCone
    {P : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    {δ : ℝ}
    {y : Fin (n + 1) → ℝ}
    (hvalid : is_valid_inequality P c δ)
    (hy : y ∈ homogenized_cone P) :
    c ⬝ᵥ (fun i ↦ y i.succ) ≤ δ * y 0 := by
  -- Extend the valid inequality from `P` to `convexHull ℝ P`, then unfold the cone witness.
  have hvalidHull : is_valid_inequality (convexHull ℝ P) c δ :=
    (is_valid_inequality_convexHull_iff).2 hvalid
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hx, rfl⟩
  have htail : (fun i ↦ (t • homogenized_point x) i.succ) = t • x := by
    funext i
    simp [homogenized_point]
  have hy0 : (t • homogenized_point x) 0 = t := by
    simp [homogenized_point]
  -- The lifted inequality scales with the homogenizing coefficient `t`.
  calc
    c ⬝ᵥ (fun i ↦ (t • homogenized_point x) i.succ) = t * (c ⬝ᵥ x) := by
      rw [htail, dotProduct_smul]
      simp [smul_eq_mul]
    _ ≤ t * δ := by
      exact mul_le_mul_of_nonneg_left (is_valid_inequality_iff.mp hvalidHull hx) ht
    _ = δ * (t • homogenized_point x) 0 := by
      rw [hy0]
      ring

/-- If a point of the homogenized cone of `P` makes a valid inequality tight and
its equality face `face_set P c δ` is nonempty, the point belongs to the homogenized cone
of that face. -/
lemma mem_homogenizedCone_face_set_of_eq
    {P : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    {δ : ℝ}
    {y : Fin (n + 1) → ℝ}
    (hvalid : is_valid_inequality P c δ)
    (hface_nonempty : (face_set P c δ).Nonempty)
    (hy : y ∈ homogenized_cone P)
    (hyEq : c ⬝ᵥ (fun i ↦ y i.succ) = δ * y 0) :
    y ∈ homogenized_cone (face_set P c δ) := by
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hxHull, rfl⟩
  by_cases ht_zero : t = 0
  · obtain ⟨x₀, hx₀⟩ := hface_nonempty
    -- When the homogenizing scalar vanishes, reuse any point of the nonempty face.
    simpa [ht_zero] using zero_mem_homogenizedCone_of_mem hx₀
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_zero)
    have htail : (fun i ↦ (t • homogenized_point x) i.succ) = t • x := by
      funext i
      simp [homogenized_point]
    have hy0 : (t • homogenized_point x) 0 = t := by
      simp [homogenized_point]
    have hx_eq : c ⬝ᵥ x = δ := by
      have hyEq' : t * (c ⬝ᵥ x) = δ * t := by
        rw [htail, dotProduct_smul, smul_eq_mul] at hyEq
        simpa [hy0] using hyEq
      nlinarith
    have hhalfspace :
        P ⊆ (dotProductStrongDual c).toLinearMap ⁻¹' Set.Iic δ := by
      intro u hu
      simpa [dotProductStrongDual_apply] using is_valid_inequality_iff.mp hvalid hu
    have hxFaceHull : x ∈ convexHull ℝ (face_set P c δ) := by
      have hxSlice :
          x ∈ convexHull ℝ P ∩ (dotProductStrongDual c).toLinearMap ⁻¹' ({δ} : Set ℝ) := by
        refine ⟨hxHull, ?_⟩
        simp [dotProductStrongDual_apply, hx_eq]
      have hface_preimage :
          P ∩ (dotProductStrongDual c).toLinearMap ⁻¹' ({δ} : Set ℝ) = face_set P c δ := by
        ext u
        simp [face_set, linear_hyperplane, dotProductStrongDual_apply]
      have hslice :
          convexHull ℝ P ∩ (dotProductStrongDual c).toLinearMap ⁻¹' ({δ} : Set ℝ) =
            convexHull ℝ (P ∩ (dotProductStrongDual c).toLinearMap ⁻¹' ({δ} : Set ℝ)) := by
        exact
          convexHull_inter_hyperplane_eq P (dotProductStrongDual c).toLinearMap δ hhalfspace
      rw [hslice] at hxSlice
      rw [hface_preimage] at hxSlice
      exact hxSlice
    -- Replace the ambient convex-hull witness with a face-convex-hull witness.
    exact (mem_homogenized_cone_iff _ _).2 ⟨t, ht, x, hxFaceHull, rfl⟩
