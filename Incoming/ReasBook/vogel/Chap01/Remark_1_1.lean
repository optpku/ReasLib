/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Fredholm

/-!
# Fredholm blur formulas

This remark records the pointwise unit-interval Fredholm operator, the Gaussian kernel,
and the entries of its midpoint-quadrature matrix.
-/

open scoped Interval

/- vogel | Chap01.Remark_1_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Remark_1_1
Remark 1.1-extra-1 (1). Equation (1.1) is already the canonical pointwise formula
for `Fredholm1D.operator`. The source-side restrictions `0 < x < 1` are standing context
for the model, not inputs needed by the identity itself. -/
#check (_root_.Fredholm1D.operator_apply :
  ∀ (k f : ℝ → ℝ) (x : ℝ),
    Fredholm1D.operator k f x = ∫ t in (0 : ℝ)..1, k (x - t) * f t)

/- Remark 1.1-extra-1 (2). Equation (1.2) is already the defining formula for
`Fredholm1D.gaussianKernel`. The positivity assumptions on `C` and `γ` do not change the
formula, so the canonical formula theorem is checked directly. -/
#check (_root_.Fredholm1D.gaussianKernel_apply :
  ∀ (C γ x : ℝ), Fredholm1D.gaussianKernel C γ x = C * Real.exp (-(x ^ 2) / (2 * γ ^ 2)))

/- Remark 1.1-extra-1 (3). Equation (1.3) is already the entrywise formula for
`Fredholm1D.midpointMatrix`. -/
#check (_root_.Fredholm1D.midpointMatrix_apply :
  ∀ (n : ℕ) (C γ : ℝ) (i j : Fin n),
    Fredholm1D.midpointMatrix n C γ i j =
      let h : ℝ := 1 / n
      h * C * Real.exp (-((((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * h) ^ 2) / (2 * γ ^ 2))))
