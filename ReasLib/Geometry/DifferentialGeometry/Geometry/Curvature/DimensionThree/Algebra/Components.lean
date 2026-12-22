/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic

noncomputable section

namespace DifferentialGeometry

/-- The Kronecker symbol for real matrices in dimension three. -/
def Geometry.Curvature.delta3 (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- The three-dimensional Kronecker symbol is symmetric. -/
theorem Geometry.Curvature.delta3_symm (i j : Fin 3) :
    Geometry.Curvature.delta3 i j = Geometry.Curvature.delta3 j i := by
  simp only [Geometry.Curvature.delta3, eq_comm]

namespace Dim3Reaction

variable (R : Fin 3 → Fin 3 → ℝ)

/-- The components of the square of the Ricci matrix. -/
def Rsq (i j : Fin 3) : ℝ := ∑ p, R i p * R p j

/-- The squared Frobenius norm of the Ricci matrix. -/
def normSq : ℝ := ∑ i, ∑ j, R i j * R i j

end Dim3Reaction

end DifferentialGeometry
