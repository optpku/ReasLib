/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Fourier.Matrix

/-!
# Two-dimensional discrete Fourier transforms

For two independent nonzero axis lengths, the forward and inverse normalized
discrete Fourier transforms are complex-linear endomorphisms of rectangular
matrices. The formulas below give their two-sided matrix actions and scaled
exponential coordinate sums.
-/

open scoped Matrix BigOperators

/- vogel | Chap05.Definition_5_7 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_7.Fourier2D
The normalized forward transform applies the Fourier matrix on each axis.
-/
#check (_root_.Matrix.dft2D :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y],
    Matrix (Fin n_x) (Fin n_y) ℂ →ₗ[ℂ] Matrix (Fin n_x) (Fin n_y) ℂ)

/- The forward matrix action multiplies by the row-axis Fourier matrix on the left
and the transpose of the column-axis Fourier matrix on the right. -/
#check (_root_.Matrix.dft2D_def :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ),
    Matrix.dft2D n_x n_y f =
      Matrix.normalizedFourier n_x * f * (Matrix.normalizedFourier n_y)ᵀ)

/- Expanding the two normalized Fourier kernels and canceling their square-root
normalizations gives the negative-phase double sum in Vogel's (5.24). -/
#check (_root_.Matrix.dft2D_apply_exp :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (f : Matrix (Fin n_x) (Fin n_y) ℂ) (i : Fin n_x) (j : Fin n_y),
    ((Real.sqrt n_x : ℂ) * Real.sqrt n_y) * Matrix.dft2D n_x n_y f i j =
      ∑ i' : Fin n_x, ∑ j' : Fin n_y,
        f i' j' *
          Complex.exp
            (-Complex.I * 2 * Real.pi *
              ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))))

/- The normalized inverse transform applies the conjugate transpose of the
Fourier matrix on each axis. -/
#check (_root_.Matrix.invDFT2D :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y],
    Matrix (Fin n_x) (Fin n_y) ℂ →ₗ[ℂ] Matrix (Fin n_x) (Fin n_y) ℂ)

/- The inverse matrix action multiplies by the row-axis adjoint on the left
and the transpose of the column-axis adjoint on the right. -/
#check (_root_.Matrix.invDFT2D_def :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (g : Matrix (Fin n_x) (Fin n_y) ℂ),
    Matrix.invDFT2D n_x n_y g =
      (Matrix.normalizedFourier n_x)ᴴ * g * ((Matrix.normalizedFourier n_y)ᴴ)ᵀ)

/- Expanding the conjugated Fourier kernels gives a positive-phase double sum.
Scaling the inverse entry by the reciprocal product of the square roots of the
axis lengths gives the reciprocal product of the lengths as the sum's prefactor. -/
#check (_root_.Matrix.invDFT2D_apply_exp :
  ∀ (n_x n_y : ℕ) [NeZero n_x] [NeZero n_y]
    (g : Matrix (Fin n_x) (Fin n_y) ℂ) (i : Fin n_x) (j : Fin n_y),
    (((Real.sqrt n_x : ℂ) * Real.sqrt n_y)⁻¹) * Matrix.invDFT2D n_x n_y g i j =
      (n_x * n_y : ℂ)⁻¹ *
        ∑ i' : Fin n_x, ∑ j' : Fin n_y,
          g i' j' *
            Complex.exp
              (Complex.I * 2 * Real.pi *
                ((((i : ℕ) * (i' : ℕ) : ℂ) / n_x) +
                  (((j : ℕ) * (j' : ℕ) : ℂ) / n_y))))
