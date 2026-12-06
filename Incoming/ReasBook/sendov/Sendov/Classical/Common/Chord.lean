/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
public import ReasLib.Analysis.SpecialFunctions.BetaMoments
public import ReasLib.Analysis.SpecialFunctions.QuadraticIntegrals

/-!
# Chord bounds and the Beta integrals

Both halves of the argument replace a power of the quadratic by a power of its chord and
integrate.  The blog post does this twice, with different weights:

* with weight `t`, to bound `∫₀¹ t β(t)^{(n-2)/2}` in the proof of `α ≤ 17`;
* with weight `t³`, to bound `∫₀¹ t³ Q^{(n-4)/2}` in the large-degree argument.

Both reduce to a Beta integral, and the split is the same in both cases, so it is proved once:
`Real.integral_normalizedQuadratic_le_chord_add_tail` bounds `∫₀¹ t^k QQ^r` by the chord integral over `[0,1/c]` plus
`QQ 1 ^ r / (k+1)`, for any natural `k`, leaving the Beta value to be substituted afterwards.

The informal write-up instead uses `QQ ≤ exp(-ct)` and the Gamma integral
`∫₀^∞ t³ e^{-rct} dt = 6/(rc)⁴`.  The Beta route uses finite interval integrals and gives a strictly sharper
constant, since
`6/((s+1)(s+2)(s+3)(s+4)) ≤ 6/s⁴` (`Real.beta_cubic_moment_le_six_div_pow`), so every numerical constant
downstream of the Gamma bound stays valid.

## Main statements

* `intervalIntegral.integral_mul_rpow_one_sub`, `intervalIntegral.integral_cube_mul_rpow_one_sub`: the Beta values;
* `intervalIntegral.integral_mul_rpow_one_sub_mul`, `intervalIntegral.integral_cube_mul_rpow_one_sub_mul`: the same, scaled to `[0,1/c]`;
* `Real.integral_normalizedQuadratic_le_chord_add_tail`: the split, for an arbitrary weight `t^k`;
* `Real.integral_mul_normalizedQuadratic_le_tail`, `Real.integral_cube_mul_normalizedQuadratic_le_tail`: the two instances used.
-/

public section

namespace Sendov.Classical

#check (_root_.intervalIntegral.integral_mul_rpow_one_sub :
  ∀ {s : ℝ} (hs : 0 < s),
    (∫ x in (0 : ℝ)..1, x * (1 - x) ^ s) = 1 / ((s + 1) * (s + 2)))

#check (_root_.intervalIntegral.integral_cube_mul_rpow_one_sub :
  ∀ {s : ℝ} (hs : 0 < s),
    (∫ x in (0 : ℝ)..1, x ^ 3 * (1 - x) ^ s)
      = 6 / ((s + 1) * (s + 2) * (s + 3) * (s + 4)))

#check (_root_.Real.beta_cubic_moment_le_six_div_pow :
  ∀ {s : ℝ} (hs : 0 < s),
    6 / ((s + 1) * (s + 2) * (s + 3) * (s + 4)) ≤ 6 / s ^ 4)

#check (_root_.intervalIntegral.integral_mul_rpow_one_sub_mul :
  ∀ {s c : ℝ} (hs : 0 < s) (hc : 0 < c),
    (∫ t in (0 : ℝ)..1 / c, t * (1 - c * t) ^ s) = 1 / (c ^ 2 * ((s + 1) * (s + 2))))

#check (_root_.intervalIntegral.integral_cube_mul_rpow_one_sub_mul :
  ∀ {s c : ℝ} (hs : 0 < s) (hc : 0 < c),
    (∫ t in (0 : ℝ)..1 / c, t ^ 3 * (1 - c * t) ^ s)
      = 6 / (c ^ 4 * ((s + 1) * (s + 2) * (s + 3) * (s + 4))))

/- sendov | Sendov.Classical.Common | HigherDerivativeSendov_2026.Sendov.Classical.Common.Chord: the general chord and endpoint bound. -/
#check (_root_.Real.integral_normalizedQuadratic_le_chord_add_tail :
  ∀ {c A : ℝ} (hfeas : c ^ 2 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1)
    {r : ℝ} (hr : 0 < r) (k : ℕ),
    (∫ t in (0 : ℝ)..1, t ^ k * Real.normalizedQuadratic c A t ^ r)
      ≤ (∫ t in (0 : ℝ)..1 / c, t ^ k * (1 - c * t) ^ r) +
        Real.normalizedQuadratic c A 1 ^ r / (k + 1))

#check (_root_.Real.integral_normalizedQuadratic_le_of_le_coeff :
  ∀ {c₁ c₂ A : ℝ} (hle : c₁ ≤ c₂) (hfeas : c₂ ^ 2 ≤ A) {r : ℝ} (hr : 0 ≤ r)
    (k : ℕ),
    (∫ t in (0 : ℝ)..1, t ^ k * Real.normalizedQuadratic c₂ A t ^ r)
      ≤ ∫ t in (0 : ℝ)..1, t ^ k * Real.normalizedQuadratic c₁ A t ^ r)

#check (_root_.Real.integral_mul_normalizedQuadratic_le_tail :
  ∀ {c A : ℝ} (hfeas : c ^ 2 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1)
    {r : ℝ} (hr : 0 < r),
    (∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic c A t ^ r)
      ≤ 1 / (c ^ 2 * ((r + 1) * (r + 2))) + Real.normalizedQuadratic c A 1 ^ r / 2)

#check (_root_.Real.integral_cube_mul_normalizedQuadratic_le_tail :
  ∀ {c A : ℝ} (hfeas : c ^ 2 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1)
    {r : ℝ} (hr : 0 < r),
    (∫ t in (0 : ℝ)..1, t ^ 3 * Real.normalizedQuadratic c A t ^ r)
      ≤ 6 / (c ^ 4 * ((r + 1) * (r + 2) * (r + 3) * (r + 4))) +
        Real.normalizedQuadratic c A 1 ^ r / 4)

/-- The chord integral with weight `t`, over `[0, 1/c]`. -/
lemma integral_chord_lin {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1 / c, t * (1 - c * t) ^ s) = 1 / (c ^ 2 * ((s + 1) * (s + 2))) :=
  _root_.intervalIntegral.integral_mul_rpow_one_sub_mul hs hc

/-- The integral is antitone in `c`: raising `c` lowers `QQ` pointwise on `[0,1]`.  Note that
nonnegativity is only needed for the *larger* `c`; for the smaller one it comes free from the
pointwise comparison.  (`Sendov.Classical.integral_anti` in `FiniteRange.Batch` is the same trick applied
to the degree instead.) -/
lemma integral_QQ_anti {c₁ c₂ A : ℝ} (hle : c₁ ≤ c₂) (hfeas : c₂ ^ 2 ≤ A) {r : ℝ} (hr : 0 ≤ r)
    (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ k * Real.normalizedQuadratic c₂ A t ^ r)
      ≤ ∫ t in (0 : ℝ)..1, t ^ k * Real.normalizedQuadratic c₁ A t ^ r :=
  _root_.Real.integral_normalizedQuadratic_le_of_le_coeff hle hfeas hr k

/-- The instance with weight `t`, used for `α ≤ 17`. -/
theorem integral_le_tail_lin {c A : ℝ} (hfeas : c ^ 2 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic c A t ^ r)
      ≤ 1 / (c ^ 2 * ((r + 1) * (r + 2))) + Real.normalizedQuadratic c A 1 ^ r / 2 :=
  _root_.Real.integral_mul_normalizedQuadratic_le_tail hfeas hc hc1 hr

/-- The instance with weight `t³`, used by the large-degree argument. -/
theorem integral_le_tail_cube {c A : ℝ} (hfeas : c ^ 2 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Real.normalizedQuadratic c A t ^ r)
      ≤ 6 / (c ^ 4 * ((r + 1) * (r + 2) * (r + 3) * (r + 4))) +
        Real.normalizedQuadratic c A 1 ^ r / 4 :=
  _root_.Real.integral_cube_mul_normalizedQuadratic_le_tail hfeas hc hc1 hr

end Sendov.Classical
