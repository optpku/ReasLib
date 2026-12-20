/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.RectangularFrobenius
public import ReasLib.Analysis.Matrix.RectangularSpectralSet
public import ReasLib.Analysis.InnerProductSpace.MetricProjection

/-!
# Frobenius projections onto rectangular spectral sets

For a nonempty closed convex set of singular-value profiles invariant under
coordinate permutations and sign changes, the Frobenius projection set of a
matrix onto the corresponding spectral set is obtained by Euclidean projection
of its ordered singular-value vector. Each projected profile is placed on the
rectangular diagonal in the original left and right singular bases.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix

variable {m n : ℕ}

/-- For a nonempty closed convex profile set with absolutely permutation-symmetric indicator,
the Frobenius projection set onto its rectangular spectral set is the image of the Euclidean
projection set of the ordered singular values, using the original left and right singular bases. -/
theorem projection_rectangularSpectralSet_eq_image
    (C : Set (Fin (min m n) → ℝ))
    (hC_abs : Function.IsAbsolutelyPermutationSymmetric (extendedIndicator C))
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (U : orthogonalGroup (Fin m) ℝ) (V : orthogonalGroup (Fin n) ℝ)
    (hsvd : X = orthogonalRectangularDiagonal U V (singular_value_function X)) :
    P[rectangularSpectralSet C] X =
      (fun z : EuclideanSpace ℝ (Fin (min m n)) ↦ orthogonalRectangularDiagonal U V z.ofLp) ''
        P[WithLp.ofLp ⁻¹' C] (WithLp.toLp 2 (singular_value_function X)) := by
  let D : Set (EuclideanSpace ℝ (Fin (min m n))) := WithLp.ofLp ⁻¹' C
  let σ : EuclideanSpace ℝ (Fin (min m n)) := WithLp.toLp 2 (singular_value_function X)
  let realize (z : EuclideanSpace ℝ (Fin (min m n))) := orthogonalRectangularDiagonal U V z.ofLp
  change P[rectangularSpectralSet C] X = realize '' P[D] σ
  have hD_nonempty : D.Nonempty := by
    obtain ⟨z, hz⟩ := hC_nonempty
    exact ⟨WithLp.toLp 2 z, hz⟩
  have hD_closed : IsClosed D :=
    hC_closed.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin (min m n) ↦ ℝ))
  have hD_convex : Convex ℝ D :=
    hC_convex.linear_preimage (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (min m n) ↦ ℝ)).toLinearMap
  obtain ⟨z, hz⟩ := projection_mapping_nonempty_of_nonempty_isClosed D hD_nonempty hD_closed σ
  have hzC : z.ofLp ∈ C := (mem_of_mem_projection_mapping hz : z ∈ D)
  have hproj : realize z ∈ P[rectangularSpectralSet C] X := by
    apply mem_projection_mapping_iff_norm_le.mpr
    constructor
    · rw [mem_rectangularSpectralSet_iff]
      dsimp [realize]
      rw [singularValues_orthogonalDiagonal_eq_abs_descending]
      exact hC_abs.descendingAbs_mem hzC
    · intro W hW
      have hσW : WithLp.toLp 2 (singular_value_function W) ∈ D := by
        change singular_value_function W ∈ C
        exact mem_rectangularSpectralSet_iff.mp hW
      calc
        ‖realize z - X‖ = ‖z - σ‖ := by
          change ‖orthogonalRectangularDiagonal U V z.ofLp - X‖ = ‖z - σ‖
          conv_lhs => rw [hsvd]
          exact orthogonalRectangularDiagonal_distance U V z.ofLp (singular_value_function X)
        _ ≤ ‖WithLp.toLp 2 (singular_value_function W) - σ‖ :=
          (mem_projection_mapping_iff_norm_le.mp hz).2 _ hσW
        _ ≤ ‖W - X‖ := singularValueDistance_le_frobeniusDistance W X
  have himage : realize z ∈ realize '' P[D] σ := ⟨z, hz, rfl⟩
  have hleft := projection_mapping_subsingleton _
    (convex_rectangularSpectralSet C hC_abs hC_closed hC_convex) X
  have hright := projection_mapping_subsingleton D hD_convex σ
  ext Y
  constructor
  · intro hY
    rw [hleft hY hproj]
    exact himage
  · rintro ⟨w, hw, rfl⟩
    rw [hright hw hz]
    exact hproj

end Matrix
