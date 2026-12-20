/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic

/-!
# Matrix representations of linear maps

A linear function from a finite coordinate module over a commutative
semiring acts by multiplication by a unique matrix. For a real linear map
from a finite matrix space to a coordinate space, each output coordinate
can be written as the trace pairing `trace (Aᵀ * X)` with a fixed
coefficient matrix `A`.
-/

@[expose] public section

namespace IsLinearMap

/-- A linear function on a finite coordinate module over a commutative semiring has a unique
matrix whose multiplication on coordinate vectors agrees with the function. -/
theorem existsUnique_matrix {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (T : (ι → R) → (κ → R)) (hT : IsLinearMap R T) :
    ∃! A : Matrix κ ι R, ∀ x : ι → R, T x = Matrix.mulVec A x := by
  refine ⟨LinearMap.toMatrix' (IsLinearMap.mk' T hT), ?_, ?_⟩
  · intro x
    exact (LinearMap.toMatrix'_mulVec (IsLinearMap.mk' T hT) x).symm
  · intro B hB
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact (hB x).symm

end IsLinearMap

open scoped Matrix

/-- Every real linear map from a finite matrix space to a finite coordinate space is given
coordinatewise by transpose trace pairings with a family of matrices. -/
theorem exists_matrix_trace_representation {m n k : ℕ}
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin k → ℝ)) :
    ∃ A : Fin k → Matrix (Fin m) (Fin n) ℝ,
      ∀ X, 𝒜 X = fun r ↦ Matrix.trace ((A r)ᵀ * X) := by
  classical
  let bM := Matrix.stdBasis ℝ (Fin m) (Fin n)
  let bK := Pi.basisFun ℝ (Fin k)
  let A : Fin k → Matrix (Fin m) (Fin n) ℝ :=
    fun r i j ↦ (LinearMap.toMatrix bM bK 𝒜) r (i, j)
  refine ⟨A, ?_⟩
  intro X
  ext r
  have hsingle (i : Fin m) (j : Fin n) :
      Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℝ) := by
    simp [Matrix.smul_single]
  have hX :
      𝒜 X r = 𝒜 (∑ i, ∑ j, Matrix.single i j (X i j)) r := by
    symm
    simpa using congrArg (fun Y : Matrix (Fin m) (Fin n) ℝ ↦ 𝒜 Y r) (Matrix.matrix_eq_sum_single X).symm
  calc
    𝒜 X r = 𝒜 (∑ i, ∑ j, Matrix.single i j (X i j)) r := hX
    _ = ∑ i, ∑ j, 𝒜 (Matrix.single i j (X i j)) r := by
      simp
    _ = ∑ i, ∑ j, X i j * 𝒜 (Matrix.single i j (1 : ℝ)) r := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsingle, map_smul]
      simp
    _ = ∑ i, ∑ j, A r i j * X i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 𝒜 (Matrix.single i j (1 : ℝ)) r = A r i j by
        simp [A, bM, bK, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]]
      rw [mul_comm]
    _ = Matrix.trace ((A r)ᵀ * X) := by
      rw [show Matrix.trace ((A r)ᵀ * X) = ∑ j, ∑ i, A r i j * X i j by
        simp [Matrix.trace, Matrix.mul_apply]]
      rw [Finset.sum_comm]

