/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerLaw

/-!
# Discrete Tikhonov quadrature profiles

The power-law identities give the filter, its squared deviation from one,
and that squared deviation weighted by two spectral decay factors.
-/

public section

/- vogel | Chap07.Theorem_7_29 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_29.QuadratureProfile

Helper for Theorem 7.29: on the algebraic singular-value mode
`c * k^{-p}`, the discrete Tikhonov filter is the rational profile with scale
parameter `((n * α) / c) * k^p`.
-/
#check (@_root_.Tikhonov.discreteTikhonov_powerLaw :
  ∀ {n : ℕ} {α c p : ℝ}, 0 < c → ∀ k : ℕ+,
    SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) =
      1 / (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p))

/- Helper for Theorem 7.29: the squared discrete Tikhonov filter deviation on
the algebraic singular-value mode is a rational function of the scaled mode
parameter.
-/
#check (@_root_.Tikhonov.discreteTikhonov_sub_one_sq_powerLaw :
  ∀ {n : ℕ} {α c p : ℝ}, 0 < c → 0 < α → ∀ k : ℕ+,
    (SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) - 1) ^ 2 =
      ((((n : ℝ) * α) / c) ^ 2 * (k : ℝ) ^ (2 * p)) /
        (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) ^ 2)

/- Helper for Theorem 7.29: the squared discrete Tikhonov filter deviation,
multiplied by the source-side decay laws `c * k^{-p}` and `b * k^{-q}`, has
the exact power-profile needed for the spectral numerator rewrite.
-/
#check (@_root_.Tikhonov.discreteTikhonov_sub_one_sq_mul_decay_powerLaw :
  ∀ {n : ℕ} {α b c p q : ℝ}, 0 < c → 0 < α → ∀ k : ℕ+,
    (SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) - 1) ^ 2 *
        (c * (k : ℝ) ^ (-p)) * (b * (k : ℝ) ^ (-q)) =
      (b * ((n : ℝ) * α) ^ 2 / c) * (k : ℝ) ^ (p - q) /
        (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) ^ 2)

namespace TikhonovGcv

lemma discreteTikhonov_eq_modeProfile
    {n : ℕ} {α c p : ℝ} (h_c : 0 < c) (k : ℕ+) :
    SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) =
      1 / (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) :=
  _root_.Tikhonov.discreteTikhonov_powerLaw h_c k

lemma discreteTikhonov_sub_one_sq_eq_modeProfile
    {n : ℕ} {α c p : ℝ} (h_c : 0 < c) (h_alpha : 0 < α) (k : ℕ+) :
    (SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) - 1) ^ 2 =
      ((((n : ℝ) * α) / c) ^ 2 * (k : ℝ) ^ (2 * p)) /
        (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) ^ 2 :=
  _root_.Tikhonov.discreteTikhonov_sub_one_sq_powerLaw h_c h_alpha k

lemma discreteTikhonov_sub_one_sq_mul_decay_eq_modeProfile
    {n : ℕ} {α b c p q : ℝ} (h_c : 0 < c) (h_alpha : 0 < α) (k : ℕ+) :
    (SpectralFilter.discreteTikhonov n α (c * (k : ℝ) ^ (-p)) - 1) ^ 2 *
        (c * (k : ℝ) ^ (-p)) * (b * (k : ℝ) ^ (-q)) =
      (b * ((n : ℝ) * α) ^ 2 / c) * (k : ℝ) ^ (p - q) /
        (1 + (((n : ℝ) * α) / c) * (k : ℝ) ^ p) ^ 2 :=
  _root_.Tikhonov.discreteTikhonov_sub_one_sq_mul_decay_powerLaw h_c h_alpha k

end TikhonovGcv
