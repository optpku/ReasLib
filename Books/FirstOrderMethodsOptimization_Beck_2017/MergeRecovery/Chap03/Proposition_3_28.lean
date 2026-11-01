import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/- Proposition 3.28 is `source-facing` in the chapter spectral-subdifferential API. The
matrix-side owner declarations are `symmetricMaxEigenvalue` and
`symmetricRankOne_mem_innerProductSubdifferentialAt_symmetricMaxEigenvalue` from Proposition 3.4,
while the chapter bridge/view owner is `innerProductSubdifferentialAt` from Theorem 3.4. The affine
transport step is governed upstream by `subdifferential_precompose_affineMap_subset` from
Theorem 3.19, so the canonical bridge owner here is the affine map
`affineSymmetricMatrixMap A₀ A : Em →ᵃ[ℝ] 𝕊`. For the coefficient family `A : Fin m → 𝕊^n`,
the source-facing affine matrix combination `A₀ + ∑ i, x i • A i` is kept explicit through the
apply lemma for that affine map, and the displayed subgradient vector is its coordinate
quadratic-form view `(yᵀ Aᵢ y)_i`. -/

section

open Matrix InnerProductSpace
open WithLp (toLp)

variable {m n : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "𝕊" => symmetricMatrices n

private noncomputable def source0_affineSymmetricMatrixLinear (A : Fin m → 𝕊) : Em →ₗ[ℝ] 𝕊 where
  toFun x := ∑ i, x i • A i
  map_add' x y := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [Finset.smul_sum, smul_smul]

/- The affine symmetric-matrix family `x ↦ A₀ + ∑ i, xᵢ Aᵢ` as an affine map `Em →ᵃ[ℝ] 𝕊`. -/
section

variable [NeZero n]

/- The maximum-eigenvalue objective obtained by composing `symmetricMaxEigenvalue` with the affine
map `x ↦ A₀ + ∑ i, xᵢ Aᵢ`. -/
private lemma affineSpectralSubgradientVector_mem_subdifferential_via_pullback
    (A0 : 𝕊) (A : Fin m → 𝕊) (x : Em) (y : En) (hy_norm : ‖y‖ = 1)
    (hy_eigen :
      affineSymmetricMatrixMap A0 A x *ᵥ y =
        symmetricMaxEigenvalue (affineSymmetricMatrixMap A0 A x) • y) :
    affineSpectralSubgradientVector A y ∈
      innerProductSubdifferentialAt (affineSymmetricMaxEigenvalue A0 A) x := by
  -- Route correction: keep the affine-pullback proof in this file; the prior failure was
  -- structural target ownership, not a defect in the spectral-subgradient argument.
  have hMatrixOwner :
      ((toDualMap ℝ 𝕊 (symmetricRankOne y) : StrongDual ℝ 𝕊) : Module.Dual ℝ 𝕊) ∈
        subdifferential (fun Z : 𝕊 ↦ ((symmetricMaxEigenvalue Z : ℝ) : EReal))
          (affineSymmetricMatrixMap A0 A x) :=
    -- Package the matrix-side eigenvector witness in the owner-level form required by
    -- `subdifferential_precompose_affineMap_subset`.
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.rankOne_mem_ownerSubdifferential_symmetricMaxEigenvalue")
      (affineSymmetricMatrixMap A0 A x) y hy_norm hy_eigen
  have hPullOwner :
      ((toDualMap ℝ Em (affineSpectralSubgradientVector A y) : StrongDual ℝ Em) :
          Module.Dual ℝ Em) ∈
        subdifferential (fun z : Em ↦ ((affineSymmetricMaxEigenvalue A0 A z : ℝ) : EReal))
          x := by
    -- Pull the owner witness back along the affine matrix map and identify the pulled-back dual.
    have hPull :=
      (subdifferential_precompose_affineMap_subset
        (fun Z : 𝕊 ↦ ((symmetricMaxEigenvalue Z : ℝ) : EReal))
        (affineSymmetricMatrixMap A0 A) x)
        ⟨((toDualMap ℝ 𝕊 (symmetricRankOne y) : StrongDual ℝ 𝕊) : Module.Dual ℝ 𝕊),
          hMatrixOwner, rfl⟩
    simpa [affineSymmetricMaxEigenvalue, (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixMap_linear_eq"),
      (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixLinear_dualMap_rankOne_eq")] using hPull
  have hPullStrong :
      toDualMap ℝ Em (affineSpectralSubgradientVector A y) ∈
        subdifferentialAt (affineSymmetricMaxEigenvalue A0 A) x := by
    -- Return from the owner subdifferential to the strong-dual view used by
    -- `innerProductSubdifferentialAt`.
    rw [subdifferentialAt, mem_strongDualSubdifferential]
    simpa using hPullOwner
  -- Finally rewrite the strong-dual witness back to the Euclidean/vector-side subgradient.
  exact (mem_innerProductSubdifferentialAt_iff).mpr hPullStrong

/- Proposition 3.28: the coefficient vector
`(yᵀ A₁ y, yᵀ A₂ y, ..., yᵀ A_m y)` is a Euclidean subgradient of
`x ↦ λ_max (A₀ + ∑ i, xᵢ Aᵢ)` at `x` whenever `y` is a normalized eigenvector for the largest
eigenvalue of `A₀ + ∑ i, xᵢ Aᵢ`. -/
theorem source0_affineSpectralSubgradientVector_mem_euclideanSubdifferentialAt
    (A0 : 𝕊) (A : Fin m → 𝕊) (x : Em) (y : En) (hy_norm : ‖y‖ = 1)
    (hy_eigen :
      (A0 + ∑ i, x i • A i) *ᵥ y =
        symmetricMaxEigenvalue (A0 + ∑ i, x i • A i) • y) :
    affineSpectralSubgradientVector A y ∈
      innerProductSubdifferentialAt
        (fun z : Em ↦ symmetricMaxEigenvalue (A0 + ∑ i, z i • A i)) x := by
  -- Reuse the established affine-pullback proof for the source-facing item entry.
  have hy_eigen_map :
      affineSymmetricMatrixMap A0 A x *ᵥ y =
        symmetricMaxEigenvalue (affineSymmetricMatrixMap A0 A x) • y := by
    simpa [affineSymmetricMatrixMap_apply] using hy_eigen
  simpa [affineSymmetricMaxEigenvalue, affineSymmetricMatrixMap_apply] using
    affineSpectralSubgradientVector_mem_subdifferential_via_pullback
      A0 A x y hy_norm hy_eigen_map

end
end
