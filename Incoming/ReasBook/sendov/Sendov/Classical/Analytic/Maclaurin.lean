/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.MeanInequalities

/-!
# Maclaurin's inequality, top case

The origin inequality uses
`(1/N) ∑ⱼ ∏_{k≠j} bₖ ≤ ((1/N) ∑ₖ bₖ) ^ (N-1)`, or `p_{N-1} ≤ p₁^{N-1}`
for the elementary symmetric means. Multisets count repeated roots with
their multiplicities. The direct multiset AM–GM proof counts occurrences
without converting to the Finset-indexed Mathlib statement. The argument
for the top case uses Bernoulli’s inequality in place of the general route
through Rolle’s theorem and real-rootedness of derivatives.

Writing `E s` for the sum of products omitting one occurrence, splitting off
`a` gives `E (a ::ₘ t) = t.prod + a * E t` for a nonempty tail. If the tail has
cardinality `n` and positive mean `u`, write `w = (a + n * u) / ((n + 1) * u)`.
After the induction hypothesis and the product-form AM–GM bound, dividing by
`u^n` reduces the Maclaurin step to Bernoulli's inequality
`1 + n * (w - 1) ≤ w^n`. The AM–GM step uses the same `w` and divides by
`u^(n + 1)`, applying Bernoulli with exponent `n + 1`.
-/

open Multiset

/- sendov | Sendov.Classical.Analytic | HigherDerivativeSendov_2026.Sendov.Classical.Analytic.Maclaurin -/
#check (_root_.Multiset.esymm_card_pred_le : ∀ (s : Multiset ℝ),
  (∀ x ∈ s, 0 ≤ x) → s ≠ 0 →
    s.esymm (s.card - 1) ≤ s.card * (s.sum / s.card) ^ (s.card - 1))

#check (_root_.Multiset.prod_le_mean_pow : ∀ (s : Multiset ℝ),
  (∀ x ∈ s, 0 ≤ x) → s.prod ≤ (s.sum / s.card) ^ s.card)

#check (_root_.Multiset.esymm_card_cons : ∀ (a : ℝ) (t : Multiset ℝ), t ≠ 0 →
  (a ::ₘ t).esymm t.card = t.prod + a * t.esymm (t.card - 1))

namespace Sendov.Classical

/-- Splitting off one element of a real multiset with a nonempty tail expresses the
degree-`t.card` elementary symmetric sum as `t.prod + a * t.esymm (t.card - 1)`. -/
public theorem esymm_card_cons (a : ℝ) (t : Multiset ℝ) (ht : t ≠ 0) :
    (a ::ₘ t).esymm t.card = t.prod + a * t.esymm (t.card - 1) :=
  _root_.Multiset.esymm_card_cons a t ht

end Sendov.Classical
