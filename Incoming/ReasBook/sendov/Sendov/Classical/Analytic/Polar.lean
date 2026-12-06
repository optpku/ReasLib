/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Complex.AffineNorm
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PolarInequalities
public import ReasLib.Analysis.Complex.UnitDisk
public import ReasLib.Analysis.Normed.MultisetProducts
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-!
# The polar inequality, up to the branch point

The polar identity says

  `(∏ q) ∏ⱼ (1 - a zⱼ) = n ∫₀¹ ∏ⱼ (t(1-a²)qⱼ + a) dt`,   `(∏ q) ∏ⱼ (a - zⱼ) = n`.

The Möbius estimate `|a - zⱼ| ≤ |1 - a zⱼ|`, valid because `zⱼ` lies in the closed unit disk
and `a` is real with `|a| ≤ 1`, therefore gives

  `n = |(∏ q) ∏ (a - zⱼ)| ≤ |(∏ q) ∏ (1 - a zⱼ)| = n |∫₀¹ ∏ⱼ (t(1-a²)qⱼ + a) dt|`,

and after the integral triangle inequality

  `1 ≤ ∫₀¹ ∏ⱼ |a + t(1-a²)qⱼ| dt`.                                    (⋆)

**`(⋆)` is the branch point of the whole argument.**  The high-degree route relaxes it by
AM–GM into the raw polar inequality `(1Q)` of `Sendov.Classical.Reduction.Setup`; the low-degree route
for `2 ≤ n ≤ 5` (see `docs/plan-low-degrees.md`) instead bounds each factor by `a + (1-a²)t`
and integrates a quartic.  Neither may be folded into the other, so `(⋆)` is stated on its own.

The derivation of `(⋆)` uses no division. Splitting the blog post's quotient
`∏(1-azⱼ)/(a-zⱼ)` into its numerator and denominator identities avoids needing
`p'(a) ≠ 0` for this step.

## Main statements

* `Complex.norm_sub_le_norm_one_sub_mul`: the Möbius estimate.
* `Sendov.Classical.one_le_integral_prod_norm`: the branch point `(⋆)`.
* `Sendov.Classical.prod_norm_le_Ppolar`: AM–GM on the squared factors, followed by
  the square-moment bound `∑ ‖qⱼ‖² ≤ n-1`, gives the pointwise quadratic-mean bound.
* `Sendov.Classical.one_le_integral_Ppolar`: the raw polar inequality `(1Q)`.
-/

public section

namespace Sendov.Classical

open MeasureTheory

/- sendov | Sendov.Classical.Analytic | HigherDerivativeSendov_2026.Sendov.Classical.Analytic.Polar -/
#check (_root_.Sendov.Classical.one_le_integral_prod_norm :
  ∀ {n : ℕ}, 2 ≤ n → ∀ {a : ℝ}, |a| ≤ 1 →
    ∀ {z q : Multiset ℂ}, (∀ w ∈ z, ‖w‖ ≤ 1) →
    (q.prod * (z.map (fun w => 1 - (a : ℂ) * w)).prod
      = (n : ℂ) * ∫ t in (0 : ℝ)..1,
          (q.map (fun v => (a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v)).prod) →
    q.prod * (z.map (fun w => (a : ℂ) - w)).prod = (n : ℂ) →
    1 ≤ ∫ t in (0 : ℝ)..1,
        (q.map (fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖)).prod)

#check (_root_.Complex.norm_sub_le_norm_one_sub_mul :
  ∀ {a : ℝ}, |a| ≤ 1 → ∀ {z : ℂ}, ‖z‖ ≤ 1 →
    ‖(a : ℂ) - z‖ ≤ ‖1 - (a : ℂ) * z‖)

#check (_root_.Multiset.norm_prod : ∀ (s : Multiset ℂ),
    ‖s.prod‖ = (s.map (fun w => ‖w‖)).prod)

#check (_root_.Complex.norm_sq_add_real_mul : ∀ (a s : ℝ) (v : ℂ),
    ‖(a : ℂ) + (s : ℂ) * v‖ ^ 2 = a ^ 2 + 2 * a * s * v.re + s ^ 2 * ‖v‖ ^ 2)

#check (_root_.Complex.sum_norm_sq_split : ∀ (a s : ℝ) (q : Multiset ℂ),
    (q.map (fun v => ‖(a : ℂ) + (s : ℂ) * v‖ ^ 2)).sum
      = (q.card : ℝ) * a ^ 2 + 2 * a * s * ((q.map (fun v => v.re)).sum)
        + s ^ 2 * ((q.map (fun v => ‖v‖ ^ 2)).sum))

#check (_root_.Complex.sum_norm_sq_le_card : ∀ (q : Multiset ℂ), (∀ v ∈ q, ‖v‖ ≤ 1) →
    (q.map (fun v => ‖v‖ ^ 2)).sum ≤ (q.card : ℝ))

#check (_root_.Sendov.Classical.continuous_prod_norm : ∀ (a : ℝ) (q : Multiset ℂ),
    Continuous fun t : ℝ =>
      (q.map (fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖)).prod)

#check (_root_.Sendov.Classical.prod_norm_le_Ppolar :
  ∀ {n : ℕ}, 2 ≤ n → ∀ {a x t : ℝ} {q : Multiset ℂ},
    q.card = n - 1 → (∀ v ∈ q, ‖v‖ ≤ 1) →
    (q.map (fun v => v.re)).sum = ((n : ℝ) - 1) * x →
    (q.map (fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖)).prod
      ≤ Ppolar a x t ^ (((n : ℝ) - 1) / 2))

#check (_root_.Sendov.Classical.one_le_integral_Ppolar :
  ∀ {n : ℕ}, 2 ≤ n → ∀ {a x : ℝ} {q : Multiset ℂ},
    q.card = n - 1 → (∀ v ∈ q, ‖v‖ ≤ 1) →
    (q.map (fun v => v.re)).sum = ((n : ℝ) - 1) * x →
    (1 ≤ ∫ t in (0 : ℝ)..1,
      (q.map (fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖)).prod) →
    1 ≤ ∫ t in (0 : ℝ)..1, Ppolar a x t ^ (((n : ℝ) - 1) / 2))

/-- The norm of a complex multiset product is the product of norms. -/
lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun w => ‖w‖)).prod :=
  Multiset.norm_prod s

/-- The sum of squared norms in the closed unit disk is at most the multiset cardinality. -/
lemma sum_norm_sq_le_card (q : Multiset ℂ) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1) :
    (q.map (fun v => ‖v‖ ^ 2)).sum ≤ (q.card : ℝ) :=
  Complex.sum_norm_sq_le_card q hq1

/-- Norms distribute over a mapped multiset product. -/
lemma norm_prod_map (s : Multiset ℂ) (f : ℂ → ℂ) :
    ‖(s.map f).prod‖ = (s.map (fun w => ‖f w‖)).prod := by
  simp only [Multiset.norm_prod, Multiset.map_map, Function.comp_def]

/-- The product of the norms of the images of a multiset is nonnegative. -/
lemma prod_map_norm_nonneg (s : Multiset ℂ) (f : ℂ → ℂ) :
    0 ≤ (s.map (fun w => ‖f w‖)).prod :=
  Multiset.prod_map_nonneg (fun w _ => norm_nonneg (f w))

end Sendov.Classical
