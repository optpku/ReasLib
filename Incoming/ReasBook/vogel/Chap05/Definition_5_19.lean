/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Matrix.CirculantApproximation.Basic

/-!
# Best circulant approximation

The admissible set `𝒞_n` is the range of `Matrix.circulant` on complex vectors
of length `n`. A best circulant approximation to `A` belongs to this set
and minimizes the Frobenius norm `‖C - A‖` over it.
-/

/- vogel | Chap05.Definition_5_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_19
Definition 5.19. Best circulant approximation of a complex square matrix.
-/
#check (_root_.Matrix.IsBestCirculantApproximation :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → Prop)
