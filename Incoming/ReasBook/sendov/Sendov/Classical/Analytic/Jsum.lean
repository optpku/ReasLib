/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Algebra.BigOperators.MultisetProducts
public import ReasLib.Analysis.Complex.ReciprocalSums
public import ReasLib.Analysis.Normed.MultisetProducts

/-!
# Estimating `J ∑ⱼ 1/zⱼ`

The origin argument uses the conjugated centroid identity to estimate `∑ⱼ 1/zⱼ`.
On the unit circle the inverse equals the conjugate. Since the entries of `z`
and `q` lie in the closed unit disk, `|J| = 1` forces every entry onto that circle.
The inverse–conjugate defect yields

  `J ∑ⱼ 1/zⱼ = a (n-1) J - n J (x+iy) + O_≤( (n/(n-1)) (1 - |J|²) )`.

A single application of the defect bound to the entries of `z` together with the
conjugates of the entries of `q` controls both substitutions.

The expression on the `z` side is division-free: the weighted sum is written as
`q.prod * Multiset.sumEraseProd z`. Nonzero entries suffice for the reciprocal
clearing identity. If `z.prod = 0`, at most one erasure product survives, so the
left side has norm at most one while the bound is `n / (n - 1) > 1`.
The application uses entries of `q` that are reciprocals of nonzero numbers.
The estimate uses Lean's total inverse and also permits zero entries of `q`.

## Main statements

* `Complex.norm_mul_sumEraseProd_sub_le_of_centroid`: the estimate above.
* `Multiset.norm_sumEraseProd_le_one_of_prod_eq_zero`: the zero-product erasure bound.
* `Multiset.prod_mul_sum_inv`: reciprocal clearing for nonzero entries.
-/

@[expose] public section

namespace Sendov.Classical

/- sendov | Sendov.Classical.Analytic | HigherDerivativeSendov_2026.Sendov.Classical.Analytic.Jsum -/
#check (@_root_.Complex.norm_mul_sumEraseProd_sub_le_of_centroid :
    ∀ {n : ℕ} (hn : 2 ≤ n) {a x y : ℝ} {z q : Multiset ℂ}
    (hqcard : q.card = n - 1)
    (hz1 : ∀ w ∈ z, ‖w‖ ≤ 1) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1)
    (hcent : ((n : ℂ) - 1) * ((a : ℂ) + z.sum) = (n : ℂ) * (q.map (fun v => (a : ℂ) - v⁻¹)).sum)
    (hxy : q.sum = ((n : ℂ) - 1) * ((x : ℂ) + (y : ℂ) * Complex.I)),
    ‖q.prod * Multiset.sumEraseProd z
        - ((a : ℂ) * ((n : ℂ) - 1) - (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))
            * (q.prod * z.prod)‖
      ≤ ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (‖q.prod‖ * ‖z.prod‖) ^ 2))

#check (_root_.Multiset.norm_sumEraseProd_le_one_of_prod_eq_zero :
    ∀ (s : Multiset ℂ), (∀ w ∈ s, ‖w‖ ≤ 1) → s.prod = 0 → ‖Multiset.sumEraseProd s‖ ≤ 1)

#check (_root_.Multiset.prod_mul_sum_inv :
    ∀ (s : Multiset ℂ), (∀ w ∈ s, w ≠ 0) →
      s.prod * (s.map (fun w => w⁻¹)).sum = Multiset.sumEraseProd s)

/-! ### Multiset identities and norm bounds -/

/-- Summing the real parts of a multiset gives the real part of its sum. -/
lemma sum_map_re (s : Multiset ℂ) : (s.map (fun v => v.re)).sum = s.sum.re :=
  (map_multiset_sum Complex.reAddGroupHom s).symm

/-- The norm of the sum of the mapped entries is bounded by the sum of their norms. -/
lemma norm_sum_map_le (s : Multiset ℂ) (f : ℂ → ℂ) :
    ‖(s.map f).sum‖ ≤ (s.map (fun w => ‖f w‖)).sum := by
  simpa only [Multiset.map_map, Function.comp_def] using norm_multiset_sum_le (s.map f)

/-- The product of a multiset of points in the closed unit disk has norm at most one. -/
lemma norm_prod_le_one : ∀ (s : Multiset ℂ), (∀ w ∈ s, ‖w‖ ≤ 1) → ‖s.prod‖ ≤ 1 :=
  Multiset.norm_prod_le_one

/-- For nonzero entries, multiplying the sum of reciprocals by the product gives
the sum of products omitting one occurrence. -/
lemma prod_mul_sum_inv : ∀ (s : Multiset ℂ), (∀ w ∈ s, w ≠ 0) →
    s.prod * (s.map (fun w => w⁻¹)).sum = Multiset.sumEraseProd s :=
  Multiset.prod_mul_sum_inv

/-! ### The estimate -/

/-- Under the centroid and mean identities, the product-weighted erasure sum is
within `n / (n - 1)` times `1 - ‖q.prod * z.prod‖²` of the centroid expression. -/
theorem Jsum_estimate {n : ℕ} (hn : 2 ≤ n) {a x y : ℝ} {z q : Multiset ℂ}
    (hqcard : q.card = n - 1)
    (hz1 : ∀ w ∈ z, ‖w‖ ≤ 1) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1)
    (hcent : ((n : ℂ) - 1) * ((a : ℂ) + z.sum) = (n : ℂ) * (q.map (fun v => (a : ℂ) - v⁻¹)).sum)
    (hxy : q.sum = ((n : ℂ) - 1) * ((x : ℂ) + (y : ℂ) * Complex.I)) :
    ‖q.prod * Multiset.sumEraseProd z
        - ((a : ℂ) * ((n : ℂ) - 1) - (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))
            * (q.prod * z.prod)‖
      ≤ ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (‖q.prod‖ * ‖z.prod‖) ^ 2) :=
  Complex.norm_mul_sumEraseProd_sub_le_of_centroid (a := a) (x := x) (y := y)
    (z := z) (q := q) hn hqcard hz1 hq1 hcent hxy

end Sendov.Classical
