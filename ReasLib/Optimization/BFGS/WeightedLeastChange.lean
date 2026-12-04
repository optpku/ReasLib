module

public import ReasLib.Optimization.BFGS.InverseUpdate
public import ReasLib.Optimization.Broyden.WeightedLeastChange
import ReasLib.Optimization.Broyden.Specializations

public section

open Matrix

namespace BFGS

variable {n : ℕ}

/-- For symmetric `H` and symmetric nonsingular `M`, if `sᵀy > 0` and `M s = M⁻¹ y`,
the inverse BFGS update of `H` is symmetric, sends the gradient difference `y` to the
step `s`, and uniquely minimizes `weightedFrobeniusNorm M (Hhat - H)` among symmetric
matrices `Hhat` satisfying that inverse secant equation. -/
theorem inverseUpdate_isUniqueWeightedMinimizer
    (H M : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (hH : H.IsSymm) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hsy : 0 < dotProduct s y) (hMs : M.mulVec s.ofLp = (M⁻¹).mulVec y.ofLp) :
    let Hbar := inverseUpdate H y s
    let objective : Matrix (Fin n) (Fin n) ℝ → ℝ := fun Hhat ↦ weightedFrobeniusNorm M (Hhat - H)
    let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {Hhat | Hhat.IsSymm ∧ satisfiesQuasiNewtonEquation Hhat.toEuclideanLin y s}
    (Hbar.IsSymm ∧ satisfiesQuasiNewtonEquation Hbar.toEuclideanLin y s) ∧
      IsMinOn objective feasibleSet Hbar ∧
      ∀ Hhat : Matrix (Fin n) (Fin n) ℝ, Hhat ∈ feasibleSet →
        IsMinOn objective feasibleSet Hhat → Hhat = Hbar := by
  have hBfgs : symmetrizedBroydenLimit H y s s = inverseUpdate H y s := by
    rw [Broyden.symmetrizedLimit_eq_dfp H y s hH, DFP.update_eq_inverseUpdate_swap]
  simpa [hBfgs, satisfiesQuasiNewtonEquation, satisfiesQuasiNewtonEquationHessianForm] using
    (Broyden.symmetrizedLimit_isUniqueWeightedMinimizer H M s y s hH hM hMdet hsy hMs)

/-- For symmetric `H` and symmetric nonsingular `M`, if `sᵀy > 0` and `M s = M⁻¹ y`,
the inverse BFGS update minimizes `weightedFrobeniusNorm M (Hhat - H)` over symmetric
matrices `Hhat` sending the gradient difference `y` to the step `s`. -/
theorem inverseUpdate_isMinOn_weightedFrobenius
    (H M : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (hH : H.IsSymm) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (hsy : 0 < dotProduct s y) (hMs : M.mulVec s.ofLp = (M⁻¹).mulVec y.ofLp) :
    let Hbar := inverseUpdate H y s
    let objective : Matrix (Fin n) (Fin n) ℝ → ℝ := fun Hhat ↦ weightedFrobeniusNorm M (Hhat - H)
    let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {Hhat | Hhat.IsSymm ∧ satisfiesQuasiNewtonEquation Hhat.toEuclideanLin y s}
    IsMinOn objective feasibleSet Hbar := by
  exact (inverseUpdate_isUniqueWeightedMinimizer H M s y hH hM hMdet hsy hMs).2.1

end BFGS
