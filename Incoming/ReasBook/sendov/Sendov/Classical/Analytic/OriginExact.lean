/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.OriginInequalities

/-!
# The origin inequality

This file closes the origin channel, deriving `(origin-exact)` — the hypothesis `horigin` of
`Sendov.Classical.polar_origin_incompatible` — from the triangle inequality `(tri)` of
`Sendov.Classical.Analytic.Origin`, the two origin identities, and the defect estimate of
`Sendov.Classical.Analytic.Jsum`.

The chain is:

* **(f1aq)**  The two origin identities express `F(1) + (n-1) a (x+iy) ∫₀¹F` exactly, in terms of
  `J = (∏ qⱼ)(∏ zⱼ)` and the weighted erasure sum. The defect estimate gives
  `(-1)^(n-1) J·W/n` plus an error of size at most `a(1-|J|²)/(n-1)`, where
  `W = a²(n-1) + 1 - a(x+iy)`. Taking norms gives `(tri-2)`.
* **(grow)**  `‖W‖ ≥ 2an/(n-1)`, which makes `|J|·‖W‖/n + a(1-|J|²)/(n-1)` non-decreasing in
  `|J|` on `[0,1]`, so `|J|` may be replaced by `1` to obtain `(tri-3)`. The growth bound reduces to
  `(n-1)²a² - (3n-1)a + (n-1) > 0`, whose discriminant `(3n-1)² - 4(n-1)³` is negative exactly
  from `n ≥ 5` on.  **This is the only place the hypothesis `n ≥ 5` is used.**
* **Eliminating `y`.**  `|s + it| ≤ s + t²/(2s)` for `s > 0`, applied to `W`, whose real part
  `a²(n-1) + 1 - ax` is at least `a²(n-1)`, and whose imaginary part is `-ay` with
  `y² ≤ 1 - x²`.

## Main statements

* `Sendov.Classical.origin_exact`: `(origin-exact)`, in exactly the form `polar_origin_incompatible` wants;
* `Sendov.Classical.two_mul_div_le_norm_originCoeff`: the lower bound `‖W‖ ≥ 2an/(n-1)`.
-/

open Complex (I)
open Sendov.Classical

/- sendov | Sendov.Classical.Analytic | HigherDerivativeSendov_2026.Sendov.Classical.Analytic.OriginExact
The raw origin inequality `(origin-exact)` from the two signed origin identities. -/
#check (@_root_.Sendov.Classical.origin_exact :
    ∀ {n : ℕ} (hn : 5 ≤ n) {a x y α : ℝ} {z q : Multiset ℂ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hqcard : q.card = n - 1) (hq0 : q ≠ 0)
    (hz1 : ∀ w ∈ z, ‖w‖ ≤ 1) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1)
    (hxy : q.sum = ((n : ℂ) - 1) * ((x : ℂ) + (y : ℂ) * I))
    (hcent : ((n : ℂ) - 1) * ((a : ℂ) + z.sum) = (n : ℂ) * (q.map (fun v => (a : ℂ) - v⁻¹)).sum)
    (hfirst : (n : ℂ) * ∫ t in (0 : ℝ)..1, Complex.affineProd a q t
      = (-1) ^ (n - 1) * q.prod * z.prod)
    (hsecond : (n : ℂ) * (q.map (fun v => 1 - (a : ℂ) * v)).prod
      = (-1) ^ (n - 1) * q.prod * (z.prod + (a : ℂ) * Multiset.sumEraseProd z))
    (hα : α = M n * (1 - a ^ 2) / 2),
    2 * α + a * x ≤ (1 - x ^ 2) / (2 * M n)
      + a ^ 2 * n * M n *
        ∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2))

/- The coefficient growth bound `(grow)`. -/
#check (@_root_.Sendov.Classical.two_mul_div_le_norm_originCoeff :
    ∀ {n : ℕ} (hn : 5 ≤ n) {a x y : ℝ} (ha0 : 0 < a) (hx : x ≤ 1),
      2 * a * (n : ℝ) / ((n : ℝ) - 1) ≤ ‖originCoeff n a x y‖)
