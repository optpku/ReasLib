/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Fredholm

/-!
# Fredholm blur and midpoint quadrature

The one-dimensional first-kind Fredholm operator on `[0, 1]` integrates
the input against a difference kernel. The Gaussian kernel has independent
amplitude and width, and its midpoint-quadrature matrix weights each sample
by the grid spacing.
-/

open scoped Interval

/- vogel | Chap01.Remark_1_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Remark_1_1.Fredholm -/
#check (_root_.Fredholm1D.operator : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ)

#check (_root_.Fredholm1D.operator_apply : ∀ (k f : ℝ → ℝ) (x : ℝ),
  _root_.Fredholm1D.operator k f x = ∫ t in (0 : ℝ)..1, k (x - t) * f t)

#check (_root_.Fredholm1D.gaussianKernel : ℝ → ℝ → ℝ → ℝ)

#check (_root_.Fredholm1D.gaussianKernel_apply : ∀ (C γ x : ℝ),
  _root_.Fredholm1D.gaussianKernel C γ x = C * Real.exp (-(x ^ 2) / (2 * γ ^ 2)))

#check (_root_.Fredholm1D.midpointMatrix : (n : ℕ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.Fredholm1D.midpointMatrix_apply : ∀ (n : ℕ) (C γ : ℝ) (i j : Fin n),
  _root_.Fredholm1D.midpointMatrix n C γ i j =
      let h : ℝ := 1 / n
      h * C * Real.exp (-((((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * h) ^ 2) / (2 * γ ^ 2))))
