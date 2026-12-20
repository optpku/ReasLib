/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Square-root realization of Gram pairings

Applying the positive semidefinite square root of a real Gram matrix to
coefficient vectors realizes their Gram pairing as a Euclidean dot product.
The realization identity is proved for two-block index sets. For fixed
coefficients the pairing is linear in the Gram matrix, so it distributes
over scaled sums of matrices.
-/

@[expose] public section

namespace Matrix

universe u

noncomputable section

open scoped MatrixOrder

/-- The linear functional `G ↦ dotProduct z (G.mulVec w)` on real matrices. -/
def gramPairing {ι : Type u} [Fintype ι] (z w : ι → ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ z).comp ((Matrix.mulVecBilin ℝ ℝ).flip w)

/-- Evaluation of the matrix-linear Gram pairing. -/
theorem gramPairing_apply {ι : Type u} [Fintype ι] (z w : ι → ℝ)
    (G : Matrix ι ι ℝ) :
    gramPairing z w G = dotProduct z (G.mulVec w) := by
  -- Evaluate the two composed bilinear maps at the matrix argument.
  rfl

/-- The canonical Euclidean square-root realization map of a real Gram matrix. -/
def gramRealization {ι : Type u} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) :
    (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.comp
    (Matrix.mulVecLin (CFC.sqrt G))

/-- Evaluation of the canonical square-root realization map. -/
theorem gramRealization_apply {ι : Type u} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (z : ι → ℝ) :
    gramRealization G z = WithLp.toLp 2 ((CFC.sqrt G).mulVec z) := by
  -- Evaluate the composite of the matrix action and the Euclidean-space equivalence.
  rfl

/-- For a positive semidefinite two-block Gram matrix, the dot product of the
square-root realizations equals the matrix Gram pairing of the coefficients. -/
theorem dotProduct_gramRealization {N : ℕ}
    (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ) (hG : G.PosSemidef)
    (z w : (Fin 2 × Fin N) → ℝ) :
    dotProduct (gramRealization G z) (gramRealization G w) = gramPairing z w G := by
  -- Positive semidefiniteness makes the square root symmetric and factors `G`.
  have gramSymm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have sqrtFactor : (CFC.sqrt G).transpose * CFC.sqrt G = G := by
    have sqrtSymm : (CFC.sqrt G).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
    calc
      (CFC.sqrt G).transpose * CFC.sqrt G = CFC.sqrt G * CFC.sqrt G := by
        rw [sqrtSymm.eq]
      _ = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  -- Move one square-root factor across the dot product and collapse the factorization.
  rw [gramRealization_apply, gramRealization_apply, gramPairing_apply]
  change dotProduct ((CFC.sqrt G).mulVec z) ((CFC.sqrt G).mulVec w) =
    dotProduct z (G.mulVec w)
  rw [Matrix.dotProduct_mulVec (v := (CFC.sqrt G).mulVec z)
    (A := CFC.sqrt G) (w := w)]
  rw [← Matrix.mulVec_transpose (A := CFC.sqrt G)
    (x := (CFC.sqrt G).mulVec z)]
  rw [Matrix.mulVec_mulVec, sqrtFactor]
  calc
    G.mulVec z ⬝ᵥ w = w ⬝ᵥ G.mulVec z := dotProduct_comm _ _
    _ = z ⬝ᵥ G.mulVec w := by
      simpa only [gramSymm.eq] using
        Matrix.dotProduct_transpose_mulVec (A := G) (x := w) (y := z)

/-- For fixed coefficient vectors, the Gram support functional is linear in the matrix. -/
theorem gramPairing_smul_add_smul {N : ℕ} (z w : (Fin 2 × Fin N) → ℝ) (a b : ℝ)
    (G H : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ) :
    gramPairing z w (a • G + b • H) =
      a * gramPairing z w G + b * gramPairing z w H := by
  -- Apply additivity and homogeneity of the matrix-linear functional.
  simp only [map_add, map_smul, smul_eq_mul]

end

end Matrix
