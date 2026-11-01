import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_30
import ReasLib.Analysis.Convex.SpectralSubdifferential
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.InnerProductSpace.Subspace
import ReasLib.Analysis.Convex.Subdifferential.Spectral

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Matrix Matrix.IsHermitian

#check (_root_.rankOneMatrix_mem_symmetricMatrices :
  ∀ {n : ℕ} (v : EuclideanSpace ℝ (Fin n)),
    vecMulVec v v ∈ symmetricMatrices n)

#check (_root_.symmetricRankOne :
  ∀ {n : ℕ}, EuclideanSpace ℝ (Fin n) → symmetricMatrices n)

#check (_root_.coe_symmetricRankOne :
  ∀ {n : ℕ} (v : EuclideanSpace ℝ (Fin n)),
    ((symmetricRankOne v : symmetricMatrices n) : Matrix (Fin n) (Fin n) ℝ) = vecMulVec v v)

#check (_root_.symmetricRankOneDualPairing_sub_eq :
  ∀ {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (X Y : symmetricMatrices n),
    ((InnerProductSpace.toDualMap ℝ (symmetricMatrices n) (symmetricRankOne v) :
        Module.Dual ℝ (symmetricMatrices n)) (Y - X) : ℝ) =
      dotProduct v ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) -
        dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v))

#check (_root_.symmetricMaxEigenvalue :
  ∀ {n : ℕ} [NeZero n], symmetricMatrices n → ℝ)

#check (_root_.symmetricMaxEigenvalue_eq_eigenvalues :
  ∀ {n : ℕ} [NeZero n] (X : symmetricMatrices n),
    symmetricMaxEigenvalue X = X.property.isHermitian.eigenvalues₀ 0)

#check (_root_.quadraticForm_le_symmetricMaxEigenvalue_of_unit :
  ∀ {n : ℕ} [NeZero n] (Y : symmetricMatrices n) (u : EuclideanSpace ℝ (Fin n)),
    ‖u‖ = 1 →
      dotProduct u ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) ≤ symmetricMaxEigenvalue Y)

/- Proposition 3.4: a unit eigenvector for the largest eigenvalue of a real symmetric matrix
produces a rank-one Euclidean subgradient of the maximum-eigenvalue function. -/
#check (_root_.symmetricRankOne_mem_euclideanSubdifferentialAt_symmetricMaxEigenvalue :
  ∀ {n : ℕ} [NeZero n] (X : symmetricMatrices n) (v : EuclideanSpace ℝ (Fin n)),
    ‖v‖ = 1 → X *ᵥ v = symmetricMaxEigenvalue X • v →
      symmetricRankOne v ∈
        euclideanSubdifferential (fun Y ↦ (symmetricMaxEigenvalue Y : EReal)) X)

/- The source inner-product formulation uses the same rank-one matrix through its
public inner-product subdifferential interface. -/
#check (_root_.symmetricRankOne_mem_innerProductSubdifferentialAt_symmetricMaxEigenvalue :
  ∀ {n : ℕ} [NeZero n] (X : symmetricMatrices n) (v : EuclideanSpace ℝ (Fin n)),
    ‖v‖ = 1 → X *ᵥ v = symmetricMaxEigenvalue X • v →
      symmetricRankOne v ∈
        innerProductSubdifferential (fun Y ↦ (symmetricMaxEigenvalue Y : EReal)) X)
