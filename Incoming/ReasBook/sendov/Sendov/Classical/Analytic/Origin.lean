/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Algebra.BigOperators.MultisetProducts
public import ReasLib.Algebra.Order.Ring.Quadratic
public import ReasLib.Analysis.Calculus.Deriv.AffineProduct
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.OriginInequalities

/-!
# The origin inequality: the pointwise estimate and `(tri)`

The origin argument controls `F(t) = ∏ⱼ (1 - a t qⱼ)` through its derivative,

  `F'(t) = -(n-1) a (x+iy) F(t) - a² t ∑ⱼ qⱼ² ∏_{k≠j} (1 - a t q_k)`,

whose error term is bounded by `a² t (n-1) β(t)^{(n-2)/2}`.  Integrating that against the
fundamental theorem of calculus and `F(0) = 1` gives the triangle inequality `(tri)`.  The
`J`-algebra that turns `(tri)` into `(origin-exact)` follows in a later file.

The error bound has three steps, in increasing order of depth:

* `∑ⱼ ‖1 - a t qⱼ‖² ≤ (n-1) β(t)`, the same expansion that produced the quadratic mean in the
  polar channel — this is where `x` enters;
* Cauchy–Schwarz, `(∑ b)² ≤ N ∑ b²`;
* **Maclaurin's inequality**, `∑ⱼ ∏_{k≠j} bₖ ≤ N (mean b)^{N-1}`. It combines with
  Cauchy–Schwarz in `Multiset.sumEraseProd_le_meanSquare`.

The blog post applies Maclaurin to `(1/(n-1)) ∑ⱼ ∏_{k≠j} |1 - a t q_k|` and then Cauchy–Schwarz.
The weighted erasure sum with constant weight one and the unweighted sum on the mapped multiset
satisfy the same cons recurrence, even when the factor map identifies distinct entries. The unweighted
sum, in turn, satisfies the recurrence for the degree-`card - 1` elementary symmetric sum.

## Main statements

* `Multiset.sumEraseProd_eq_esymm`: the two forms of `∑ⱼ ∏_{k≠j}` agree;
* `Sendov.Classical.sum_norm_sq_one_sub_le`: `∑ⱼ ‖1 - a t qⱼ‖² ≤ (n-1) β(t)`;
* `Sendov.Classical.sumEraseProd_norm_le`: the error bound `(n-1) β(t)^{(n-2)/2}`;
* `Complex.hasDerivAt_affineProd`: `F'(t) = -a ∑ⱼ qⱼ ∏_{k≠j} (1 - a t q_k)`;
* `Sendov.Classical.norm_deriv_add_le`: `‖F'(t) + (n-1) a (x+iy) F(t)‖ ≤ a² t (n-1) β(t)^{(n-2)/2}`;
* `Sendov.Classical.one_le_tri`: the triangle inequality `(tri)`.

The derivative is assembled from a *weighted* erasure sum `Multiset.sumEraseProdWeighted q g f = ∑ⱼ g(qⱼ)
∏_{k≠j} f(q_k)`: taking `g = id` gives `F'` itself, and the identity `1 - (1 - a t qⱼ) = a t qⱼ`
splits that into the main term `(∑ⱼ qⱼ) F(t)` plus `a t` times the case `g = (· ^ 2)`, which is
the residual actually being estimated.
-/

public section

namespace Sendov

/-- The normalized quadratic `1 - 2ct + At²` in the classical origin argument. -/
noncomputable abbrev QQ (c A t : ℝ) : ℝ := Real.normalizedQuadratic c A t

namespace Classical

/-- The product `F(t) = ∏ⱼ (1 - a t qⱼ)` in the classical origin argument. -/
noncomputable abbrev Fprod (a : ℝ) (q : Multiset ℂ) (t : ℝ) : ℂ := Complex.affineProd a q t

/-- Evaluating `Fprod` gives the product of the individual affine factors. -/
lemma Fprod_apply (a : ℝ) (q : Multiset ℂ) (t : ℝ) :
    Fprod a q t = (q.map (fun v => 1 - (a : ℂ) * (t : ℂ) * v)).prod := rfl

attribute [eqns Fprod_apply] Fprod

end Classical
end Sendov

/- sendov | Sendov.Classical.Analytic | HigherDerivativeSendov_2026.Sendov.Classical.Analytic.Origin
The triangle inequality `(tri)` obtained by integrating the centered derivative. -/
#check (_root_.Sendov.Classical.one_le_tri :
  ∀ {n : ℕ}, 2 ≤ n → ∀ {a x y : ℝ} {q : Multiset ℂ},
    q.card = n - 1 → q ≠ 0 → (∀ v ∈ q, ‖v‖ ≤ 1) → 0 ≤ a →
    (q.map (fun v => v.re)).sum = ((n : ℝ) - 1) * x →
    q.sum = ((n : ℂ) - 1) * ((x : ℂ) + (y : ℂ) * Complex.I) →
    1 ≤ ‖Complex.affineProd a q 1 + ((n : ℂ) - 1) * (a : ℂ)
          * ((x : ℂ) + (y : ℂ) * Complex.I) * ∫ t in (0 : ℝ)..1, Complex.affineProd a q t‖
      + a ^ 2 * ((n : ℝ) - 1) *
          ∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2))
