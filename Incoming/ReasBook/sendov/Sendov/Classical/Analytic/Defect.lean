/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import ReasLib.Analysis.Complex.InverseConjugate

@[expose] public section

/-!
# The defect lemma

For points `w₁, …, w_N` in the closed unit disk,

  `(∏ ‖wⱼ‖) · ∑ⱼ ‖wⱼ⁻¹ - conj wⱼ‖ ≤ 1 - (∏ ‖wⱼ‖)²`.

Among nonzero points, the inversion identity `1/zⱼ = conj zⱼ` holds exactly on the unit circle.
Lean's totalized inverse and conjugation also agree at zero. The origin argument uses the
defect bound to replace the inversion identities by inequalities throughout the disk, at a
cost proportional to `1 - |J|²` where `J` is the product.

The blog post proves it by writing `‖wⱼ‖ = e^{-aⱼ}`, computing `‖wⱼ⁻¹ - conj wⱼ‖ = 2 sinh aⱼ`,
and reducing to superadditivity of `sinh`. The algebraic proof splits off one point,

  `D (w ::ₘ t) = P · (r · δ_w) + r · D t`,   `r = ‖w‖`,  `P = ∏ over t`,

the pointwise fact `r · δ_w ≤ 1 - r²` and the inductive hypothesis `D t ≤ 1 - P²` leave

  `1 - r²P² - [P(1-r²) + r(1-P²)] = (1-r)(1-P)(1-rP) ≥ 0`,

which is immediate for `r, P ∈ [0,1]`.

The bound includes points at the origin. There the totalized inverse `wⱼ⁻¹` is `0`,
and the factor `‖wⱼ‖` makes the left-hand side of the pointwise bound vanish. The right-hand
side is `1`, so the inequality is strict at zero. This avoids the limiting argument in the
informal proof.

## Main statements

* `Complex.norm_mul_norm_inv_sub_conj_le` gives the pointwise bound.
* `Complex.prod_norm_mul_sum_norm_inv_sub_conj_le` gives the multiset bound.
-/

namespace Sendov.Classical

/-! ### Products of norms -/

#check (_root_.Complex.prod_norm_nonneg :
  ∀ (s : Multiset ℂ), 0 ≤ (s.map (fun z => ‖z‖)).prod)

#check (_root_.Complex.prod_norm_le_one :
  ∀ (s : Multiset ℂ), (∀ z ∈ s, ‖z‖ ≤ 1) → (s.map (fun z => ‖z‖)).prod ≤ 1)

/-! ### The pointwise fact -/

#check (_root_.Complex.norm_mul_norm_inv_sub_conj_le :
  ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖w‖ * ‖w⁻¹ - (starRingEnd ℂ) w‖ ≤ 1 - ‖w‖ ^ 2)

/-! ### The lemma -/

/- sendov | Sendov.Classical.Analytic | HigherDerivativeSendov_2026.Sendov.Classical.Analytic.Defect -/
#check (_root_.Complex.prod_norm_mul_sum_norm_inv_sub_conj_le :
  ∀ (s : Multiset ℂ), (∀ z ∈ s, ‖z‖ ≤ 1) →
    (s.map (fun z => ‖z‖)).prod * (s.map (fun z => ‖z⁻¹ - (starRingEnd ℂ) z‖)).sum
      ≤ 1 - ((s.map (fun z => ‖z‖)).prod) ^ 2)

/-- **The defect lemma.** The product of the norms of points in the closed unit disk
times the sum of their inverse-minus-conjugate norms is at most one minus the square
of the product. -/
theorem defect : ∀ (s : Multiset ℂ), (∀ z ∈ s, ‖z‖ ≤ 1) →
    (s.map (fun z => ‖z‖)).prod * (s.map (fun z => ‖z⁻¹ - (starRingEnd ℂ) z‖)).sum
      ≤ 1 - ((s.map (fun z => ‖z‖)).prod) ^ 2 :=
  _root_.Complex.prod_norm_mul_sum_norm_inv_sub_conj_le

end Sendov.Classical
