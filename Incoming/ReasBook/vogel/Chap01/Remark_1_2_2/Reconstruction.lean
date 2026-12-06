/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Applications.Tikhonov

/-!
# Finite-dimensional Tikhonov reconstruction

For a rectangular real matrix `K` and a real parameter `α`, the reconstruction
of `d` applies `(Kᵀ * K + α • 1)⁻¹ * Kᵀ` to `d`.
-/

open scoped Matrix

universe u v

#check (@_root_.Tikhonov.reconstruction :
  ∀ {m : Type u} {n : Type v} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n],
    Matrix m n ℝ → ℝ → EuclideanSpace ℝ m → EuclideanSpace ℝ n)

/- vogel | Chap01.Remark_1_2_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Remark_1_2_2.Reconstruction
The defining formula for `Tikhonov.reconstruction`.
-/
#check (@_root_.Tikhonov.reconstruction_eq :
  ∀ {m : Type u} {n : Type v} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℝ) (α : ℝ) (d : EuclideanSpace ℝ m),
    Tikhonov.reconstruction K α d =
      Matrix.toEuclideanLin ((Kᵀ * K + α • (1 : Matrix n n ℝ))⁻¹ * Kᵀ) d)
