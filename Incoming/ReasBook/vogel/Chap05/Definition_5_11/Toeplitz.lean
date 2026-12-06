/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.Toeplitz

/-!
# Toeplitz matrices

An integer-indexed coefficient function `t` determines a square Toeplitz matrix
whose entry in row `i` and column `j` is `t` evaluated at the signed offset `i - j`.
-/

universe u

/- vogel | Chap05.Definition_5_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_11.Toeplitz -/
#check (@_root_.Matrix.toeplitzByDiag_apply :
  ∀ {α : Type u} (n : ℕ) (t : ℤ → α) (i j : Fin n),
    Matrix.toeplitzByDiag n t i j = t (((i : ℕ) : ℤ) - (j : ℕ)))

#check (@_root_.Matrix.toeplitzByDiag :
  ∀ {α : Type u} (n : ℕ), (ℤ → α) → Matrix (Fin n) (Fin n) α)
