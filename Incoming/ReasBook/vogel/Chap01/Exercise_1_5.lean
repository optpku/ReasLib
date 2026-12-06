/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SpectralFilter

/-!
# Inverse bounds in Vogel's Exercise 1.5

The TSVD and Tikhonov filters satisfy the same bound on the scalar inverse
coefficient. The Tikhonov coefficient also has a normalized ratio form.
-/

/- vogel | Chap01.Exercise_1_5 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Exercise_1_5
Either filter satisfies the bound in equation (1.21) for a positive
regularization parameter α and a positive singular value s. -/
#check (@_root_.SpectralFilter.inverseBound_of_eq_tsvd_or_tikhonov :
  ∀ {w : ℝ → ℝ → ℝ} {α s : ℝ},
    (w = _root_.SpectralFilter.tsvd ∨ w = _root_.SpectralFilter.tikhonov) →
    0 < α → 0 < s → w α (s ^ 2) / s ≤ 1 / Real.sqrt α)

/- The TSVD filter from equation (1.11) satisfies (1.21). Below the cutoff the
coefficient vanishes. At or above the cutoff, α ≤ s ^ 2 gives √α ≤ s, so
reciprocal monotonicity bounds the coefficient. -/
#check (@_root_.SpectralFilter.tsvdInverseBound :
  ∀ {α s : ℝ}, 0 < α → 0 < s →
    _root_.SpectralFilter.tsvd α (s ^ 2) / s ≤ 1 / Real.sqrt α)

/- The Tikhonov filter from equation (1.13) satisfies (1.21). The estimate
s * √α ≤ α + s ^ 2 follows from (s − √α)^2 ≥ 0 and bounds the normalized
ratio after cross-multiplication through the positive denominators. -/
#check (@_root_.SpectralFilter.tikhonovInverseBound :
  ∀ {α s : ℝ}, 0 < α → 0 < s →
    _root_.SpectralFilter.tikhonov α (s ^ 2) / s ≤ 1 / Real.sqrt α)

/- Evaluating the Tikhonov filter at s ^ 2 and dividing by nonzero s gives
the normalized ratio s / (α + s ^ 2). -/
#check (@_root_.SpectralFilter.tikhonovAtSquare_div_eq_ratio :
  ∀ {α s : ℝ}, s ≠ 0 →
    _root_.SpectralFilter.tikhonov α (s ^ 2) / s = s / (α + s ^ 2))
