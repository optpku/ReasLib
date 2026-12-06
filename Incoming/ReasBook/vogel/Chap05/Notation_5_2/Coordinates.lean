/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Complex.Coordinates

open scoped Complex.FiniteDimensional

section

variable (n n_x n_y : ℕ)

/- vogel | Chap05.Notation_5_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Notation_5_2.Coordinates
Scoped notation for the textbook finite complex coordinate space `ℂ^n`. -/
#check (rfl : ℂ^[n] = EuclideanSpace ℂ (Fin n))

/- Scoped notation for complex-valued `n_x × n_y` arrays with finite
coordinate sets. -/
#check (rfl : ℂ^[n_x, n_y] = Matrix (Fin n_x) (Fin n_y) ℂ)

end
