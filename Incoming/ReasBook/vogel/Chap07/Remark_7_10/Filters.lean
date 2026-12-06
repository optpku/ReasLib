/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SpectralFilter

/-!
# Discrete TSVD and Tikhonov scalar filters

Both discrete filters evaluate their base scalar weights at the regularization
parameter `(n : ℝ) * α`, where `n` is the discrete problem size.
-/

/- vogel | Chap07.Remark_7_10 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_10.Filters
The discrete TSVD scalar filter rescales the regularization parameter by `n`.
-/
#check (_root_.SpectralFilter.discreteTsvd : (n : ℕ) → (α lam : ℝ) → ℝ)

/- Rewriting the discrete TSVD weight through the base TSVD scalar filter. -/
#check (_root_.SpectralFilter.discreteTsvd_eq_tsvd : ∀ (n : ℕ) (α lam : ℝ),
  _root_.SpectralFilter.discreteTsvd n α lam = _root_.SpectralFilter.tsvd ((n : ℝ) * α) lam)

/- The discrete TSVD weight is one at or above the rescaled cutoff and zero below it. -/
#check (_root_.SpectralFilter.discreteTsvd_eq : ∀ (n : ℕ) (α lam : ℝ),
  _root_.SpectralFilter.discreteTsvd n α lam = if ((n : ℝ) * α) ≤ lam then 1 else 0)

/- The discrete Tikhonov scalar filter rescales the regularization parameter by `n`. -/
#check (_root_.SpectralFilter.discreteTikhonov : (n : ℕ) → (α lam : ℝ) → ℝ)

/- Rewriting the discrete Tikhonov weight through the base Tikhonov scalar filter. -/
#check (_root_.SpectralFilter.discreteTikhonov_eq_tikhonov : ∀ (n : ℕ) (α lam : ℝ),
  _root_.SpectralFilter.discreteTikhonov n α lam =
    _root_.SpectralFilter.tikhonov ((n : ℝ) * α) lam)

/- The discrete Tikhonov weight divides the spectral value by its sum with the rescaled parameter. -/
#check (_root_.SpectralFilter.discreteTikhonov_eq : ∀ (n : ℕ) (α lam : ℝ),
  _root_.SpectralFilter.discreteTikhonov n α lam = lam / (lam + (n : ℝ) * α))
