/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Yuxuan Wu, Junda Ying,
         Hongjia Chen, Shengyang Xu, Zaiwen Wen
-/
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Uniform

/-! # Lipschitz control from a cocoercive pairing -/
public section
open Set

/-- A cocoercive map is Lipschitz on its domain. No completeness or convexity is needed. -/
theorem lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {s : Set E} {L : NNReal} (hL : 0 < L)
    (hg : ∀ x ∈ s, ∀ y ∈ s,
      1 / (L : ℝ) * ‖g x - g y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y)) :
    LipschitzOnWith L g s := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  have hL' : (0 : ℝ) < L := hL
  have hp : ‖g x - g y‖ ^ 2 ≤ (L : ℝ) * (‖g x - g y‖ * ‖x - y‖) := by
    have h := (hg x hx y hy).trans (real_inner_le_norm _ _)
    have hd : ‖g x - g y‖ ^ 2 / (L : ℝ) ≤ ‖g x - g y‖ * ‖x - y‖ := by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using h
    simpa only [mul_comm] using (div_le_iff₀ hL').mp hd
  by_cases hz : ‖g x - g y‖ = 0
  · rw [hz]
    positivity
  · have hn : 0 < ‖g x - g y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact (mul_le_mul_iff_right₀ hn).mp (by nlinarith [hp])

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A map `T : D → H` on a subset of a real inner product space is `β`-cocoercive, or
`β`-inverse strongly monotone, when `β > 0` and
`⟪x - y, T x - T y⟫ ≥ β ‖T x - T y‖²` for all `x, y ∈ D`. -/
@[expose] def CocoerciveOn (β : ℝ) (D : Set H) (T : D → H) : Prop :=
  0 < β ∧
    ∀ x y : D, β * ‖T x - T y‖ ^ 2 ≤ inner ℝ ((x : H) - y) (T x - T y)

/-- The cocoercivity parameter of a `β`-cocoercive map is strictly positive. -/
theorem CocoerciveOn.pos {β : ℝ} {D : Set H} {T : D → H} (hT : CocoerciveOn β D T) :
    0 < β :=
  hT.1

/-- A `β`-cocoercive map satisfies the lower bound
`β ‖T x - T y‖² ≤ ⟪x - y, T x - T y⟫` at every pair of points in its domain. -/
theorem CocoerciveOn.ineq {β : ℝ} {D : Set H} {T : D → H} (hT : CocoerciveOn β D T)
    (x y : D) :
    β * ‖T x - T y‖ ^ 2 ≤ inner ℝ ((x : H) - y) (T x - T y) :=
  hT.2 x y

namespace CocoerciveOn

/-- A cocoercive map on a subset of a real inner product space is monotone: the inner product
of the input and output differences is nonnegative for all pairs of points in the subset. -/
theorem monotone {β : ℝ} {D : Set H} {T : D → H} (hT : CocoerciveOn β D T)
    (x y : D) : 0 ≤ inner ℝ ((x : H) - y) (T x - T y) := by
  -- The positive parameter makes the squared-norm lower bound nonnegative.
  exact le_trans (mul_nonneg hT.pos.le (sq_nonneg ‖T x - T y‖)) (hT.ineq x y)

/-- For a `β`-cocoercive map, Cauchy–Schwarz bounds `β` times the squared output-difference
norm by the product of the input- and output-difference norms. -/
private lemma cocoercive_norm_product_bound
    {D : Set H} {β : ℝ} {T : D → H} (hT : CocoerciveOn β D T) :
    ∀ x y : D, β * ‖T x - T y‖ ^ 2 ≤ ‖(x : H) - y‖ * ‖T x - T y‖ := by
  intro x y
  -- Bound the inner product from above by the product of the norms.
  exact (hT.ineq x y).trans (real_inner_le_norm ((x : H) - y) (T x - T y))

/-- The cocoercivity inequality yields the pointwise `1 / β`-Lipschitz estimate. -/
-- Proof sketch: combine cocoercivity with the Cauchy--Schwarz inequality to get
-- `β * ‖T x - T y‖^2 ≤ ‖T x - T y‖ * ‖x - y‖`; if `T x = T y` the claim is immediate, and
-- otherwise divide by `‖T x - T y‖`.
private theorem norm_sub_le_inv_mul_norm_sub_of_cocoercive
    {D : Set H} {β : ℝ} {T : D → H} (hT : CocoerciveOn β D T) :
    ∀ x y : D, ‖T x - T y‖ ≤ β⁻¹ * ‖(x : H) - y‖ := by
  intro x y
  -- First convert cocoercivity into a norm product inequality.
  have hbound : β * ‖T x - T y‖ ^ 2 ≤ ‖(x : H) - y‖ * ‖T x - T y‖ :=
    cocoercive_norm_product_bound hT x y
  by_cases hxy : T x = T y
  · -- In the degenerate case the left-hand norm is zero.
    have hnonneg : 0 ≤ β⁻¹ * ‖(x : H) - y‖ := by
      exact mul_nonneg (inv_nonneg.mpr hT.pos.le) (norm_nonneg _)
    simpa [hxy] using hnonneg
  · -- Otherwise the common norm factor is positive, so we cancel it.
    have hn_pos : 0 < ‖T x - T y‖ := by
      refine norm_pos_iff.mpr ?_
      exact sub_ne_zero.mpr hxy
    have hmul : β * ‖T x - T y‖ ≤ ‖(x : H) - y‖ := by
      exact le_of_mul_le_mul_right (by simpa [pow_two, mul_assoc] using hbound) hn_pos
    have hdiv : ‖T x - T y‖ ≤ ‖(x : H) - y‖ / β := by
      rw [le_div_iff₀ hT.pos]
      simpa [mul_comm] using hmul
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

/-- A `β`-cocoercive map on a subset of a real inner product space is Lipschitz with
constant `1 / β` for the subtype metric. -/
theorem lipschitzWith
    {D : Set H} {β : ℝ} {T : D → H} (hT : CocoerciveOn β D T) :
    LipschitzWith (Real.toNNReal (1 / β)) T := by
  -- Use the pointwise estimate from cocoercivity and Cauchy–Schwarz.
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  -- Distances in the subtype domain are ambient distances, hence ambient norms.
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal _ (one_div_nonneg.mpr hT.pos.le), one_div]
  exact norm_sub_le_inv_mul_norm_sub_of_cocoercive hT x y

end CocoerciveOn
