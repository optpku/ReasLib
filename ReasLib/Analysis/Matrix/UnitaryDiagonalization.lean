/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.Phase
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Singular value decompositions from unitary diagonalization

For a complex matrix given in a unitary eigenbasis, split the diagonal eigenvalue
matrix into a unitary phase factor and a nonnegative diagonal of moduli. Absorbing the
phase factor into the left unitary basis gives a singular value decomposition with the
original right basis and the moduli in the supplied eigenvalue order.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal matrix of pointwise phases of `eigVals` belongs to
`Matrix.unitaryGroup n ℂ`. -/
theorem phaseDiagonal_mem_unitaryGroup (eigVals : n → ℂ) :
    diagonal (Complex.phaseFactor ∘ eigVals) ∈ unitaryGroup n ℂ := by
  -- It suffices to check the diagonal matrix has identity `star_mul_self`.
  rw [Matrix.mem_unitaryGroup_iff']
  calc
    star (diagonal (Complex.phaseFactor ∘ eigVals)) * diagonal (Complex.phaseFactor ∘ eigVals) =
        diagonal
          (fun i ↦ star (Complex.phaseFactor (eigVals i)) * Complex.phaseFactor (eigVals i)) := by
          simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
            Matrix.diagonal_mul_diagonal, Pi.star_apply, Function.comp_apply]
    _ = diagonal (fun _ ↦ (1 : ℂ)) := by
          congr 1
          funext i
          exact Unitary.star_mul_self_of_mem (Complex.phaseFactor_mem_unitary (eigVals i))
    _ = 1 := Matrix.diagonal_one

/-- The unitary diagonal phase correction whose entries are the phases of `eigVals`. -/
noncomputable def phaseDiagonal (eigVals : n → ℂ) : unitaryGroup n ℂ :=
  ⟨diagonal (Complex.phaseFactor ∘ eigVals), phaseDiagonal_mem_unitaryGroup eigVals⟩

/-- Splitting each diagonal entry into its phase and modulus factors the diagonal matrix. -/
theorem diagonal_eq_phaseDiagonal_mul_diagonal_norm (eigVals : n → ℂ) :
    diagonal eigVals =
      phaseDiagonal eigVals * diagonal (fun i ↦ (‖eigVals i‖ : ℂ)) := by
  change diagonal eigVals =
    diagonal (Complex.phaseFactor ∘ eigVals) * diagonal (fun i ↦ (‖eigVals i‖ : ℂ))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact (Complex.phaseFactor_mul_norm (eigVals i)).symm

/-- A unitary diagonalization of `C` with basis `U` and eigenvalues `eigVals` gives a
singular value decomposition with right basis `U`, left basis `U * phaseDiagonal eigVals`,
and diagonal entries `‖eigVals i‖` in the supplied order. -/
theorem svd_of_unitary_diagonalization
    (C : Matrix n n ℂ) (U : unitaryGroup n ℂ) (eigVals : n → ℂ)
    (hdiag : C = (U * diagonal eigVals) * (U : Matrix n n ℂ)ᴴ) :
    C =
      ((U * phaseDiagonal eigVals : unitaryGroup n ℂ) *
        diagonal (fun i ↦ (‖eigVals i‖ : ℂ))) *
      (U : Matrix n n ℂ)ᴴ := by
  -- Rewrite the diagonal factor into phase and modulus, then reassociate.
  rw [hdiag, diagonal_eq_phaseDiagonal_mul_diagonal_norm, Submonoid.coe_mul]
  simp only [Matrix.mul_assoc]

end Matrix
