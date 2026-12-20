/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PenaltyShift
public import ReasLib.Optimization.EqualityConstrained.QuadraticKKT

/-!
# Positive definiteness from a quadratic penalty

If `Z` parametrizes `ker Aᵀ`, positive definiteness of the reduced
Hessian `Zᵀ H Z` makes the quadratic form of `H` strictly positive
on every nonzero vector of that kernel. For symmetric `H`, this
implies that the full matrix `H + σ A Aᵀ` is positive definite for
some nonnegative penalty parameter `σ`.
-/

namespace Matrix

noncomputable section

variable {n m : ℕ}

/-- If `Z` parametrizes `ker Aᵀ` and the reduced Hessian `Zᵀ H Z` is positive definite,
the quadratic form of `H` is strictly positive on nonzero vectors in `ker Aᵀ`. -/
public theorem posOn_transposeKer_of_reducedHessian_posDef
    {k : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ)
    (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Zᵀ * H * Z).PosDef) :
    ∀ d : Fin n → ℝ, d ≠ 0 → Aᵀ.mulVec d = 0 → 0 < dotProduct d (H.mulVec d) := by
  intro d hd hker
  obtain ⟨u, hu⟩ := hZ.eq_mulVec d hker
  have hu_ne : u ≠ 0 := by
    -- A zero reduced coordinate vector would force the original kernel vector to vanish.
    intro hu_zero
    apply hd
    simpa [hu_zero] using hu.symm
  have htransport :
      dotProduct u ((Zᵀ * H * Z).mulVec u) = dotProduct d (H.mulVec d) := by
    calc
      dotProduct u ((Zᵀ * H * Z).mulVec u)
          = dotProduct u (Zᵀ.mulVec (H.mulVec (Z.mulVec u))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (Z.mulVec u) (H.mulVec (Z.mulVec u)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = dotProduct d (H.mulVec d) := by
              rw [hu]
  -- Transport the quadratic form to the reduced coordinates, where positivity is available.
  have hReducedPos : 0 < dotProduct u ((Zᵀ * H * Z).mulVec u) := by
    simpa only [star_trivial] using hReduced.dotProduct_mulVec_pos hu_ne
  rw [htransport] at hReducedPos
  exact hReducedPos

/-- If `H` is symmetric and `Z` parametrizes `ker Aᵀ` with positive-definite reduced
Hessian `Zᵀ H Z`, then `H + σ A Aᵀ` is positive definite for some `σ ≥ 0`. -/
public theorem exists_nonneg_penalty_posDef_of_reducedHessian_posDef
    {k : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ)
    (hHsymm : H.IsSymm)
    (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Zᵀ * H * Z).PosDef) :
    ∃ σ : ℝ, 0 ≤ σ ∧ (H + σ • (A * Aᵀ)).PosDef :=
  exists_nonneg_penalty_posDef_of_posOn_transposeKer H A hHsymm
    (posOn_transposeKer_of_reducedHessian_posDef H A Z hZ hReduced)

end

end Matrix
