/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Polynomial.RootFactorization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ReasLib.Algebra.BigOperators.MultisetProducts
public import ReasLib.Algebra.Polynomial.FactorIdentities
public import ReasLib.Analysis.Polynomial.SegmentIntegral
public import ReasLib.Analysis.Polynomial.ReciprocalRootIntegral

/-!
# The centroid, origin, and polar identities

The four identities of the blog post's Lemma 1 compare the factorizations of a
polynomial and its derivative. The centroid identity compares the coefficients
of `X^{n-1}` in `p` and `X^{n-2}` in `p'`. The second origin identity compares
the two evaluations of `p'(0)`. The first origin and polar identities use the
fundamental theorem of calculus along segments from the distinguished root `a` to
`0` and to `1/a`, respectively.

The identities have their denominators cleared. For the second origin identity,
the blog post writes
`(-1)^{n-1} (∏ zⱼ) (1 + a ∑ⱼ 1/zⱼ) = (n / ∏ qⱼ) F(1)`, with the singularities
at vanishing `zⱼ` removed. The expression `(∏ zⱼ)(∑ⱼ 1/zⱼ)` becomes the sum
`∑ⱼ ∏_{k≠j} z_k`, which is defined even when some `zⱼ` vanishes.
Multiplying by `∏ qⱼ` clears the other denominator.

The first origin formula uses `F(t) = ∏ⱼ (1 - a t qⱼ)` in
`(-1)^{n-1} ∏ zⱼ = (n / ∏ qⱼ) ∫₀¹ F(t) dt`. The polar formula
`∏ⱼ (1-azⱼ)/(a-zⱼ) = ∫₀¹ ∏ⱼ (t(1-a²)qⱼ + a) dt` uses the identity
`(∏ⱼ qⱼ) ∏ⱼ (a-zⱼ) = n` to clear its denominators. The segment formula
integrates `p'` directly, so the blog post's factored integrand
`n ∏ⱼ (t(z-a) + 1/qⱼ)` is obtained from the supplied derivative factorization
in the monic case.
-/

@[expose] public section

namespace Sendov.Classical

open Polynomial Multiset MeasureTheory

/- sendov | Sendov.Classical.Counterexample | HigherDerivativeSendov_2026.Sendov.Classical.Counterexample.Identities -/
#check (@_root_.Polynomial.centroid_eq_of_reciprocal_factors ℂ _ :
    ∀ {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} (_ : 2 ≤ n) {p : ℂ[X]} (_ : c ≠ 0)
    (_ : z.card = n - 1) (_ : q.card = n - 1)
    (_ : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (_ : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod),
    ((n : ℂ) - 1) * (a + z.sum) = (n : ℂ) * (q.map (fun v => a - v⁻¹)).sum)

#check (@_root_.Polynomial.origin_derivative_identity ℂ _ :
    ∀ {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} {p : ℂ[X]} (_ : c ≠ 0)
    (_ : z.card = n - 1) (_ : ∀ v ∈ q, v ≠ 0)
    (_ : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (_ : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod),
    (n : ℂ) * (q.map (fun v => 1 - a * v)).prod
      = (-1) ^ (n - 1) * q.prod * (z.prod + a * Multiset.sumEraseProd z))

#check (@_root_.Polynomial.eval_eq_mul_integral_derivative_segment :
    ∀ {p : ℂ[X]} {a : ℂ} (_ : p.eval a = 0) (w : ℂ),
    p.eval w = (w - a) * ∫ t in (0 : ℝ)..1, (derivative p).eval (a + (t : ℂ) * (w - a)))

#check (@_root_.Polynomial.origin_integral_identity :
    ∀ {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} {p : ℂ[X]} (_ : c ≠ 0) (_ : a ≠ 0)
    (_ : z.card = n - 1) (_ : ∀ v ∈ q, v ≠ 0) (_ : p.eval a = 0)
    (_ : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (_ : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod),
    (n : ℂ) * ∫ t in (0 : ℝ)..1, (q.map (fun v => 1 - a * (t : ℂ) * v)).prod
      = (-1) ^ (n - 1) * q.prod * z.prod)

#check (@_root_.Polynomial.reciprocal_prod_eq_natCast ℂ _ :
    ∀ {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} {p : ℂ[X]} (_ : c ≠ 0) (_ : ∀ v ∈ q, v ≠ 0)
    (_ : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (_ : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod),
    q.prod * (z.map (fun w => a - w)).prod = (n : ℂ))

#check (@_root_.Polynomial.polar_integral_identity :
    ∀ {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} {p : ℂ[X]} (_ : c ≠ 0) (_ : a ≠ 0) (_ : a ^ 2 ≠ 1)
    (_ : z.card = n - 1) (_ : q.card = n - 1) (_ : ∀ v ∈ q, v ≠ 0)
    (_ : p.eval a = 0)
    (_ : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (_ : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod),
    q.prod * (z.map (fun w => 1 - a * w)).prod
      = (n : ℂ) * ∫ t in (0 : ℝ)..1,
          (q.map (fun v => a + (t : ℂ) * (1 - a ^ 2) * v)).prod)

/-- The complex erasure sum, with one term for each occurrence in the multiset. -/
noncomputable abbrev sumEraseProd (s : Multiset ℂ) : ℂ :=
  Multiset.sumEraseProd s

/-- Erasing the head contributes the tail product, and erasing any tail occurrence
contributes a product with the head as a factor. -/
theorem sumEraseProd_cons (v : ℂ) (t : Multiset ℂ) :
    sumEraseProd (v ::ₘ t) = t.prod + v * sumEraseProd t :=
  Multiset.sumEraseProd_cons v t

variable {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} {p : ℂ[X]}

/-- **The centroid identity.**  `(n-1)(a + ∑ zⱼ) = n ∑ⱼ (a - 1/qⱼ)`: the centroid of the
zeroes equals the centroid of the critical points. -/
theorem centroid_identity (hn : 2 ≤ n) {p : ℂ[X]} (hc0 : c ≠ 0)
    (hzcard : z.card = n - 1) (hqcard : q.card = n - 1)
    (hpz : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (hpq : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod) :
    ((n : ℂ) - 1) * (a + z.sum) = (n : ℂ) * (q.map (fun v => a - v⁻¹)).sum :=
  _root_.Polynomial.centroid_eq_of_reciprocal_factors hn hc0 hzcard hqcard hpz hpq

/-- **The second origin identity**, division-free.  The blog post's form
`(-1)^{n-1}(∏ zⱼ)(1 + a ∑ 1/zⱼ) = (n/∏ qⱼ) F(1)` after clearing both denominators. -/
theorem second_origin_identity {p : ℂ[X]} (hc0 : c ≠ 0)
    (hzcard : z.card = n - 1) (hq0 : ∀ v ∈ q, v ≠ 0)
    (hpz : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (hpq : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod) :
    (n : ℂ) * (q.map (fun v => 1 - a * v)).prod
      = (-1) ^ (n - 1) * q.prod * (z.prod + a * sumEraseProd z) :=
  _root_.Polynomial.origin_derivative_identity hc0 hzcard hq0 hpz hpq

/-- **The first origin identity**, division-free.  The blog post's
`(-1)^{n-1} ∏ zⱼ = (n / ∏ qⱼ) ∫₀¹ F(t) dt` with the denominator cleared, where
`F(t) = ∏ⱼ (1 - a t qⱼ)`. -/
theorem first_origin_identity {p : ℂ[X]} (hc0 : c ≠ 0) (ha0 : a ≠ 0)
    (hzcard : z.card = n - 1) (hq0 : ∀ v ∈ q, v ≠ 0) (hpa : p.eval a = 0)
    (hpz : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (hpq : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod) :
    (n : ℂ) * ∫ t in (0 : ℝ)..1, (q.map (fun v => 1 - a * (t : ℂ) * v)).prod
      = (-1) ^ (n - 1) * q.prod * z.prod :=
  _root_.Polynomial.origin_integral_identity hc0 ha0 hzcard hq0 hpa hpz hpq

/-- **`p'(a)` two ways.**  `(∏ⱼ qⱼ) ∏ⱼ (a - zⱼ) = n`.  This is what makes the polar identity
usable without dividing: it is the denominator of the blog post's
`∏ⱼ (1-azⱼ)/(a-zⱼ)`, expressed as a product. -/
theorem prod_sub_mul_prod (hc0 : c ≠ 0) (hq0 : ∀ v ∈ q, v ≠ 0)
    (hpz : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (hpq : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod) :
    q.prod * (z.map (fun w => a - w)).prod = (n : ℂ) :=
  _root_.Polynomial.reciprocal_prod_eq_natCast hc0 hq0 hpz hpq

/-- **The polar identity**, division-free.  The blog post's
`∏ⱼ (1-azⱼ)/(a-zⱼ) = ∫₀¹ ∏ⱼ (t(1-a²)qⱼ + a) dt` with the denominator cleared using
`Sendov.Classical.prod_sub_mul_prod`. -/
theorem polar_identity (hc0 : c ≠ 0) (ha0 : a ≠ 0) (ha2 : a ^ 2 ≠ 1)
    (hzcard : z.card = n - 1) (hqcard : q.card = n - 1) (hq0 : ∀ v ∈ q, v ≠ 0)
    (hpa : p.eval a = 0)
    (hpz : p = C c * ((X - C a) * (z.map (fun w => X - C w)).prod))
    (hpq : derivative p
      = C ((n : ℂ) * c) * ((q.map (fun v => a - v⁻¹)).map (fun w => X - C w)).prod) :
    q.prod * (z.map (fun w => 1 - a * w)).prod
      = (n : ℂ) * ∫ t in (0 : ℝ)..1,
          (q.map (fun v => a + (t : ℂ) * (1 - a ^ 2) * v)).prod :=
  _root_.Polynomial.polar_integral_identity hc0 ha0 ha2 hzcard hqcard hq0 hpa hpz hpq

end Sendov.Classical
