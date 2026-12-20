/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Quotient.Coordinates
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Subspaces as solution sets of homogeneous systems

A subset of a finite coordinate space over a field is a subspace exactly when
it is the solution set of a finite homogeneous matrix equation `A *ᵥ x = 0`.
To construct the matrix from a subspace, this module takes the quotient by
that subspace and writes the quotient map in coordinates. In the other
direction, the solution set is the kernel of the matrix's linear map.
-/

public section

open scoped Matrix

universe u v

variable {K : Type u} {n : Type v} [Field K] [Fintype n]

/-- The carrier of a submodule of a finite coordinate space is the solution set of
a homogeneous matrix equation with finitely many rows. -/
lemma Submodule.exists_coe_eq_mulVec_zero_set (U : Submodule K (n → K)) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) n K, (U : Set (n → K)) = {x | A *ᵥ x = 0} := by
  classical
  let ψ : (n → K) →ₗ[K] Fin (Module.finrank K ((n → K) ⧸ U)) → K :=
    ((Module.finBasis K ((n → K) ⧸ U)).equivFun.toLinearMap).comp U.mkQ
  refine ⟨Module.finrank K ((n → K) ⧸ U), LinearMap.toMatrix' ψ, ?_⟩
  ext x
  -- Rewrite membership in the submodule through the quotient-coordinate kernel.
  constructor
  · intro hx
    have hxker : x ∈ LinearMap.ker ψ := by
      rw [quotient_coordinate_map_ker_eq_submodule (U := U)]
      exact hx
    have hψ : ψ x = 0 := by
      simpa [LinearMap.mem_ker] using hxker
    simpa [LinearMap.toMatrix'_mulVec] using hψ
  · intro hx
    have hψ : ψ x = 0 := by
      simpa [LinearMap.toMatrix'_mulVec] using hx
    have hxker : x ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker]
      exact hψ
    rw [quotient_coordinate_map_ker_eq_submodule (U := U)] at hxker
    exact hxker

/-- The carrier of the kernel of a finite matrix's linear map is the set of column
vectors `x` satisfying `A *ᵥ x = 0`. -/
lemma Matrix.coe_ker_mulVecLin_eq_zero_set {m : ℕ} (A : Matrix (Fin m) n K) :
    ((A.mulVecLin.ker : Submodule K (n → K)) : Set (n → K)) = {x | A *ᵥ x = 0} := by
  ext x
  simp [LinearMap.mem_ker]

/-- A subset of a finite coordinate space over a field is the carrier of a submodule
exactly when it is the solution set of a finite homogeneous linear system. -/
theorem set_is_linear_space_iff_eq_matrix_kernel
    (L : Set (n → K)) :
    (∃ U : Submodule K (n → K), (U : Set (n → K)) = L) ↔
      ∃ m : ℕ, ∃ A : Matrix (Fin m) n K, L = {x | A *ᵥ x = 0} := by
  constructor
  · rintro ⟨U, rfl⟩
    exact U.exists_coe_eq_mulVec_zero_set
  · rintro ⟨m, A, hA⟩
    exact ⟨A.mulVecLin.ker, A.coe_ker_mulVecLin_eq_zero_set.trans hA.symm⟩
