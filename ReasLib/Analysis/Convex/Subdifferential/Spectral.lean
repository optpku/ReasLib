/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct

/-!
# A subgradient of the largest eigenvalue

For a real symmetric matrix and a unit eigenvector for its largest eigenvalue, the
rank-one outer product of the eigenvector with itself is a subgradient of the
largest-eigenvalue function. The subgradient is represented using the Frobenius
inner product on symmetric matrices.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Matrix Matrix.IsHermitian

noncomputable section

variable {n : ℕ} [NeZero n]

/-- If `v` is a unit eigenvector of the symmetric matrix `X` for the largest
eigenvalue, then the rank-one matrix `vvᵀ` belongs to the Euclidean subdifferential of the
maximum-eigenvalue function at `X`; equivalently, via the Frobenius trace-pairing Riesz
identification, it represents a dual subgradient at `X`. -/
theorem symmetricRankOne_mem_innerProductSubdifferentialAt_symmetricMaxEigenvalue
    (X : symmetricMatrices n) (v : EuclideanSpace ℝ (Fin n)) (hv_norm : ‖v‖ = 1)
    (hv_eigen : X *ᵥ v = symmetricMaxEigenvalue X • v) :
    symmetricRankOne v ∈ innerProductSubdifferential (fun Y ↦ (symmetricMaxEigenvalue Y : EReal)) X := by
  -- Rewrite Euclidean subgradient membership to the defining affine lower-support inequality.
  rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_coe_iff]
  intro Y
  have hPair := symmetricRankOneDualPairing_sub_eq (v := v) (X := X) (Y := Y)
  have hEigenvalue :
      dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = symmetricMaxEigenvalue X := by
    let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (X : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
    have hTv : T v = symmetricMaxEigenvalue X • v := by
      apply WithLp.ofLp_injective 2
      exact hv_eigen
    have hInner := inner_product_apply_eigenvector hTv
    calc
      dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = inner ℝ v (T v) := by
        rw [dotProduct_comm]
        simpa [T] using (EuclideanSpace.inner_eq_star_dotProduct v (T v)).symm
      _ = symmetricMaxEigenvalue X * ‖v‖ ^ 2 := hInner
      _ = symmetricMaxEigenvalue X := by
        rw [hv_norm]
        simp
  have hRayleigh :=
    quadraticForm_le_symmetricMaxEigenvalue_of_unit (Y := Y) (u := v) hv_norm
  -- Normalize the dual pairing, then apply the quadratic-form upper bound.
  calc
    symmetricMaxEigenvalue X +
        (((InnerProductSpace.toDualMap ℝ (symmetricMatrices n) (symmetricRankOne v) :
            Module.Dual ℝ (symmetricMatrices n)) (Y - X) : ℝ)) =
        symmetricMaxEigenvalue X +
          (dotProduct v ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) -
            dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)) := by
      rw [hPair]
    _ = dotProduct v ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
      rw [hEigenvalue]
      ring
    _ ≤ symmetricMaxEigenvalue Y := hRayleigh
