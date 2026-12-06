/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Polynomial.SendovBoundary
import ReasLib.Algebra.BigOperators.MultisetProducts
import ReasLib.Analysis.Complex.ReciprocalSums

/-!
# Rubinstein's boundary theorem, at the zero `a = 1`

If `p` has degree `n ≥ 2`, all zeroes in the closed unit disk, and `p(1) = 0`, then `p'` has a
zero strictly inside `D(1,1)` **unless** `p = c(Xⁿ - 1)`.

The polar identity is useless here: at `a = 1` the reflected point `1/a` coincides with `a`,
`1 - a² = 0`, and the identity degenerates.  One elementary identity replaces it, obtained from
`p''(1)/p'(1)`.  Writing `p = c(X-1)Q` and `p' = ncR`, evaluation at `1` and cancellation of `c` give

  `Q(1) = n R(1)`  and  `2 Q'(1) = n R'(1)`

— the factor `2` coming from `p''(1) = 2c Q'(1)` — whence the **boundary reciprocal identity**

  `∑ⱼ qⱼ = 2 ∑ⱼ 1/(1 - zⱼ)`,   `qⱼ = 1/(1 - wⱼ)`.

Both sides are then sandwiched.  On the left `Re qⱼ ≤ ‖qⱼ‖ ≤ 1`, so the real part is at most
`n-1`; on the right `Re 1/(1-z) ≥ 1/2` for `‖z‖ ≤ 1`, because
`Re 1/(1-z) - 1/2 = (1-‖z‖²)/(2‖1-z‖²)`, so the real part is at least `n-1`.  Equality forces
`Re qⱼ = 1` for every `j`, hence `qⱼ = 1`, hence every critical point is `0`, hence
`p' = n c Xⁿ⁻¹` and `p = c(Xⁿ - 1)`.

The repeated-root case is handled before any division: if `1` is a multiple zero then `p'(1) = 0`
and `ζ = 1` is a strict witness, so under the contradiction hypothesis `p'(1) ≠ 0` and every
`zⱼ ≠ 1`.

No polar integral, origin identity, defect lemma, numerical certificate or Gauss–Lucas theorem
is used.  The two factorizations
`Polynomial.exists_unitDisk_root_factorization` and
`Polynomial.exists_reciprocal_derivative_factorization` are shared with the interior argument.
The linear-factor product and derivative evaluations are at `1`.

## Main statements

* `Polynomial.rubinstein_one` gives the strict-or-extremal alternative.
* `Polynomial.sendov_boundary_one` gives the closed-disk form `‖ζ - 1‖ ≤ 1`.
* `Multiset.sum_inv_eq_two_mul_of_prod_eq_natCast` compares reciprocal sums from the
  denominator-cleared product and erasure-sum hypotheses.
* `Complex.eq_one_of_mem_of_sum_eq_two_mul_reciprocal` gives equality for each member
  of the first disk multiset.
-/

open Polynomial

/- sendov | Sendov.Classical.Boundary | HigherDerivativeSendov_2026.Sendov.Classical.Boundary -/
#check (_root_.Polynomial.rubinstein_one :
  ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℂ[X]}, p.natDegree = n →
    (∀ w ∈ p.roots, ‖w‖ ≤ 1) → p.eval 1 = 0 →
    (∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - 1‖ < 1) ∨
      p = C p.leadingCoeff * (X ^ n - 1))

#check (_root_.Polynomial.sendov_boundary_one :
  ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℂ[X]}, p.natDegree = n →
    (∀ w ∈ p.roots, ‖w‖ ≤ 1) → p.eval 1 = 0 →
    ∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - 1‖ ≤ 1)

#check (_root_.Multiset.sum_inv_eq_two_mul_of_prod_eq_natCast (K := ℂ) :
  ∀ {n : ℕ} {Zs Qi : Multiset ℂ}, (n : ℂ) ≠ 0 →
    (∀ u ∈ Zs, u ≠ 0) → (∀ u ∈ Qi, u ≠ 0) →
    Zs.prod = (n : ℂ) * Qi.prod →
    2 * Multiset.sumEraseProd Zs = (n : ℂ) * Multiset.sumEraseProd Qi →
    (Qi.map (fun u => u⁻¹)).sum = 2 * (Zs.map (fun u => u⁻¹)).sum)

#check (_root_.Complex.eq_one_of_mem_of_sum_eq_two_mul_reciprocal :
  ∀ {N : ℕ} {qs zs : Multiset ℂ}, qs.card = N → zs.card = N →
    (∀ v ∈ qs, ‖v‖ ≤ 1) → (∀ w ∈ zs, ‖w‖ ≤ 1) → (∀ w ∈ zs, w ≠ 1) →
    qs.sum = 2 * (zs.map (fun w => ((1 : ℂ) - w)⁻¹)).sum →
    ∀ v ∈ qs, v = 1)
