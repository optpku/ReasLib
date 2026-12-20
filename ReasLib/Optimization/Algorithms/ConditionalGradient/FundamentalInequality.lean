/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ConditionalGradient.Basic
public import ReasLib.Optimization.Algorithms.ConditionalGradient.Subproblem
public import ReasLib.Optimization.Algorithms.ConditionalGradient.Stepsize
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Descent inequality for generalized conditional gradient

For a smooth term and a convex extended-real penalty, a step toward a minimizer
of the linearized subproblem decreases the upper model by the stepsize times
the generalized conditional-gradient gap, with a quadratic remainder controlled
by the smoothness constant and the squared step direction norm.

The inequality is also available in real-valued form on the effective domain.
A diameter bound on that domain gives an explicit sufficient-decrease estimate
for the adaptive trial stepsize.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 800000

universe u

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section

variable {f : E → ℝ} {g : E → EReal} {Lf : NNReal}

/-- At a point of the effective domain, the pointwise objective `f.toEReal + g` is the coercion of
the ordinary real sum. -/
lemma conditional_gradient_objective_eq_coe_real_of_mem_effective_domain
    (hg_ne_bot : ∀ y, g y ≠ ⊥) {x : E} (hx : x ∈ effective_domain g) :
    (f.toEReal + g) x = (((f x) + (g x).toReal : ℝ) : EReal) := by
  have hgx : (((g x).toReal : ℝ) : EReal) = g x :=
    EReal.coe_toReal (mem_effective_domain.mp hx).ne (hg_ne_bot x)
  rw [Pi.add_apply, ← hgx]
  simpa using (EReal.coe_add (f x) (g x).toReal).symm

/-- At a point of the effective domain, the pointwise objective `f.toEReal + g` is the coercion of
its real `toReal` value. -/
lemma conditional_gradient_objective_eq_coe_toReal_of_mem_effective_domain
    (hg_ne_bot : ∀ y, g y ≠ ⊥) {x : E} (hx : x ∈ effective_domain g) :
    (f.toEReal + g) x = ((((f.toEReal + g) x).toReal : ℝ) : EReal) := by
  rw [conditional_gradient_objective_eq_coe_real_of_mem_effective_domain hg_ne_bot hx]
  exact (EReal.coe_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).symm

/-- A conditional-gradient trial point on a segment between two domain points remains in the
effective domain under convexity. -/
lemma conditional_gradient_trial_mem_effective_domain_of_mem_Icc
    (hg_convex : is_convex_function g)
    {x p : E} (hx : x ∈ effective_domain g) (hpdom : p ∈ effective_domain g)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    x + α • (p - x) ∈ effective_domain g := by
  have hcombo : α • p + (1 - α) • x ∈ effective_domain g :=
    combo_mem_effective_domain_of_is_convex_function hg_convex hpdom hx hα
  simpa [sub_eq_add_neg, smul_sub, add_smul, add_comm, add_left_comm, add_assoc] using hcombo

/-- Conditional-gradient result: any minimizer of the generalized conditional-gradient linearized
subproblem is finite for `g`, hence belongs to `effective_domain g`. -/
lemma generalized_conditional_gradient_argmin_mem_effective_domain
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    p ∈ effective_domain g := by
  -- Rewrite the argmin witness as pointwise minimality of the linearized subproblem.
  rw [mem_generalized_conditional_gradient_argmin_iff, isMinOn_univ_iff] at hp
  have hx_sub_lt_top :
      generalized_conditional_gradient_subproblem f g x x < ⊤ := by
    -- The subproblem value at the comparison point `x` is finite because `g x` is finite.
    rw [generalized_conditional_gradient_subproblem_apply]
    exact EReal.add_lt_top (EReal.coe_ne_top _) (mem_effective_domain.mp hx).ne
  have hp_sub_ne_top :
      generalized_conditional_gradient_subproblem f g x p ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt (hp x) hx_sub_lt_top)
  have hgp_ne_top : g p ≠ ⊤ := by
    intro hgp_top
    have hp_sub_top :
        generalized_conditional_gradient_subproblem f g x p = ⊤ := by
      rw [generalized_conditional_gradient_subproblem_apply, hgp_top]
      simpa [add_comm] using EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    exact hp_sub_ne_top hp_sub_top
  -- Membership in the effective domain only asks for `g p < ⊤`.
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hgp_ne_top)

/-- Conditional-gradient result: the conditional-gradient trial point is the convex combination of `x`
and `p` with weights `1 - t` and `t`. -/
lemma conditional_gradient_segment_eq_convex_combo
    (x p : E) (t : ℝ) :
    x + t • (p - x) = (1 - t) • x + t • p := by
  -- Expand the affine step and collect the `x` and `p` terms into a convex-combination form.
  calc
    x + t • (p - x) = x + (t • p - t • x) := by
      rw [smul_sub]
    _ = (1 - t) • x + t • p := by
      simp [sub_eq_add_neg, add_smul, add_comm, add_left_comm, add_assoc]

/-- Conditional-gradient result: the quadratic remainder along the conditional-gradient segment
normalizes to the textbook factor `t^2 ‖p - x‖^2`. -/
lemma conditional_gradient_segment_quadratic_rewrite
    {x p : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((Lf : ℝ) / 2) * ‖x - (x + t • (p - x))‖ ^ (2 : ℕ) =
      (t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ (2 : ℕ) := by
  -- Rewrite the displacement as a scaled copy of `p - x`, then collapse `‖t‖` using `t ≥ 0`.
  calc
    ((Lf : ℝ) / 2) * ‖x - (x + t • (p - x))‖ ^ (2 : ℕ) =
      ((Lf : ℝ) / 2) * ‖t • (x - p)‖ ^ (2 : ℕ) := by
        rw [show x - (x + t • (p - x)) = -(t • (p - x)) by
          abel_nf]
        rw [show -(t • (p - x)) = t • (x - p) by
          simp [sub_eq_add_neg, smul_sub, add_comm, add_left_comm, add_assoc]]
    _ = ((Lf : ℝ) / 2) * (‖t‖ * ‖p - x‖) ^ (2 : ℕ) := by
        rw [norm_smul, norm_sub_rev]
    _ = ((Lf : ℝ) / 2) * (t * ‖p - x‖) ^ (2 : ℕ) := by
        rw [Real.norm_of_nonneg ht.1]
    _ = (t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ (2 : ℕ) := by
        ring

/-- Conditional-gradient result: convexity of `g` bounds the value at the conditional-gradient trial
point by the convex combination of the endpoint values. -/
lemma generalized_conditional_gradient_segment_convex_bound
    {x p : E} (hg_ne_bot : ∀ y, g y ≠ ⊥) (hg_convex : is_convex_function g)
    (hx : x ∈ effective_domain g) (hp_dom : p ∈ effective_domain g)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g (x + t • (p - x)) ≤ ((1 - t : ℝ) : EReal) * g x + (t : EReal) * g p := by
  -- Local instance justification (proof-local temporary data): the convex segment API requires a properness witness derived only for this proof.
  letI : IsProperExtendedRealFunction g :=
    { ne_bot := hg_ne_bot
      effective_domain_nonempty := ⟨x, hx⟩ }
  -- Use the Chapter 2 segment inequality after rewriting the affine step as a convex combination.
  have hsegment :=
    (is_convex_function_iff_segment_ineq.mp hg_convex) p hp_dom x hx ht
  simpa [conditional_gradient_segment_eq_convex_combo, add_comm, add_left_comm, add_assoc] using
    hsegment

-- Proof sketch: apply the Chapter 5 descent lemma to `f` on the convex effective domain of `g`
-- between `x` and `(1 - t) • x + t • p`, using convexity of `g` to keep the segment in
-- `effective_domain g` and to bound `g ((1 - t) • x + t • p)` by
-- `(1 - t) * g x + t * g p`. Rewrite the linear term with the argmin search point `p`, then use
-- `generalized_conditional_gradient_norm_eq_of_mem_argmin hp` to identify the resulting
-- first-order decrement with the canonical chapter quantity `generalized_conditional_gradient_norm f g x`.
/-- If `f` is `Lf`-smooth on `effective_domain g`, `g` is convex and nowhere `⊥`,
`x` lies in `effective_domain g`, and `p` minimizes the generalized conditional-gradient
subproblem at `x`, then for every `t ∈ [0, 1]` the pointwise composite `f.toEReal + g`
satisfies the one-step bound with decrement `generalized_conditional_gradient_norm f g x`
and quadratic remainder `(t ^ 2 * Lf / 2) * ‖p - x‖ ^ 2`. -/
theorem generalized_conditional_gradient_fundamental_inequality
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    (hg_convex : is_convex_function g)
    (hf_smooth : is_l_smooth_on f (effective_domain g) Lf)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (f.toEReal + g) (x + t • (p - x)) ≤
      (f.toEReal + g) x - (t : EReal) * generalized_conditional_gradient_norm f g x +
        (((t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ 2 : ℝ) : EReal) := by
  -- Route correction: keep the textbook structure explicit. First control the segment point in
  -- `effective_domain g`, then combine the smooth and convex segment bounds, and finally rewrite
  -- the resulting decrement as the canonical gap `generalized_conditional_gradient_norm f g x`.
  let y := x + t • (p - x)
  have hp_dom : p ∈ effective_domain g :=
    generalized_conditional_gradient_argmin_mem_effective_domain hx hp
  have hy : y ∈ effective_domain g := by
    -- Re-express the affine trial point as a convex combination and use convexity of `dom(g)`.
    rw [show y = x + t • (p - x) by rfl, conditional_gradient_segment_eq_convex_combo, add_comm]
    exact combo_mem_effective_domain_of_is_convex_function hg_convex hp_dom hx ht
  have hgx_val :
      g x = (((g x).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hx).ne (hg_ne_bot x)).symm
  have hgp_val :
      g p = (((g p).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hp_dom).ne (hg_ne_bot p)).symm
  have hgy_val :
      g y = (((g y).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hy).ne (hg_ne_bot y)).symm
  have hFy :
      (f.toEReal + g) y = (((f y + (g y).toReal : ℝ)) : EReal) := by
    -- Once `g y` is finite, the composite value is just the sum of the corresponding real values.
    change f.toEReal y + g y = _
    rw [hgy_val]
    exact (EReal.coe_add (f y) ((g y).toReal)).symm
  have hFx :
      (f.toEReal + g) x = (((f x + (g x).toReal : ℝ)) : EReal) := by
    -- The same finite-value normalization holds at the base point `x`.
    change f.toEReal x + g x = _
    rw [hgx_val]
    exact (EReal.coe_add (f x) ((g x).toReal)).symm
  have hS_value :
      generalized_conditional_gradient_norm f g x =
        (((inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal : ℝ)) : EReal) := by
    -- Realize the canonical gap by the chosen argmin point and rewrite the finite `g` values
    -- through `toReal`.
    calc
      generalized_conditional_gradient_norm f g x = generalized_conditional_gradient_gap_objective f g x p :=
        generalized_conditional_gradient_norm_eq_of_mem_argmin hp
      _ = ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p :=
        generalized_conditional_gradient_gap_objective_apply f g x p
      _ = (((inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal : ℝ)) : EReal) := by
        rw [hgx_val, hgp_val, ← EReal.coe_add, ← EReal.coe_sub]
        simp
  have hdescent :
      f y ≤
        f x + t * inner ℝ (∇ f x) (p - x) +
          (t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ (2 : ℕ) := by
    -- Apply Lemma 5.7 on the convex effective domain and then normalize the affine-step syntax.
    have hdescent_raw :=
      is_l_smooth_on_descent_lemma
        (effective_domain_convex_of_is_convex_function hg_convex)
        hf_smooth
        hx
        hy
    calc
      f y ≤
          f x + inner ℝ (∇ f x) (y - x) +
            ((Lf : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := hdescent_raw
      _ = f x + inner ℝ (∇ f x) (t • (p - x)) +
            ((Lf : ℝ) / 2) * ‖x - (x + t • (p - x))‖ ^ (2 : ℕ) := by
            rw [show y - x = t • (p - x) by
              dsimp [y]
              abel_nf,
              show y = x + t • (p - x) by rfl]
      _ = f x + t * inner ℝ (∇ f x) (p - x) +
            ((Lf : ℝ) / 2) * ‖x - (x + t • (p - x))‖ ^ (2 : ℕ) := by
            rw [inner_smul_right]
      _ = f x + t * inner ℝ (∇ f x) (p - x) +
            (t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ (2 : ℕ) := by
            rw [conditional_gradient_segment_quadratic_rewrite ht]
  have hconv_rhs_val :
      ((1 - t : ℝ) : EReal) * g x + (t : EReal) * g p =
        ((((1 - t) * (g x).toReal + t * (g p).toReal : ℝ)) : EReal) := by
    -- The convex combination on the right-hand side is finite because both endpoint values are.
    rw [hgx_val, hgp_val, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    simp
  have hconv :
      (g y).toReal ≤ (1 - t) * (g x).toReal + t * (g p).toReal := by
    -- Convert the convex EReal inequality to a real inequality once the endpoint values are known
    -- to be finite.
    have hconv_raw :=
      generalized_conditional_gradient_segment_convex_bound hg_ne_bot hg_convex hx hp_dom ht
    have hconv_raw' : g y ≤ ((1 - t : ℝ) : EReal) * g x + (t : EReal) * g p := by
      simpa [y] using hconv_raw
    have hconv_rhs_ne_top :
        ((1 - t : ℝ) : EReal) * g x + (t : EReal) * g p ≠ ⊤ := by
      rw [hconv_rhs_val]
      exact EReal.coe_ne_top _
    have hconv_toReal :
        (g y).toReal ≤ (((1 - t : ℝ) : EReal) * g x + (t : EReal) * g p).toReal :=
      EReal.toReal_le_toReal hconv_raw' (hg_ne_bot y) hconv_rhs_ne_top
    rw [hconv_rhs_val] at hconv_toReal
    simpa using! hconv_toReal
  have hinner_flip :
      inner ℝ (∇ f x) (x - p) = -inner ℝ (∇ f x) (p - x) := by
    -- The source gap uses `x - p`, while the descent estimate uses `p - x`.
    rw [← neg_sub p x, inner_neg_right]
  have htotal :
      f y + (g y).toReal ≤
        f x + (g x).toReal -
          t * (inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal) +
            (t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ (2 : ℕ) := by
    -- Add the smooth and convex bounds, then rewrite the first-order decrement into the textbook
    -- gap expression.
    calc
      f y + (g y).toReal ≤
          f x + t * inner ℝ (∇ f x) (p - x) +
            (t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ (2 : ℕ) +
              ((1 - t) * (g x).toReal + t * (g p).toReal) := by
            linarith [hdescent, hconv]
      _ = f x + (g x).toReal -
            t * (inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal) +
              (t ^ 2 * (Lf : ℝ) / 2) * ‖p - x‖ ^ (2 : ℕ) := by
            rw [hinner_flip]
            ring
  -- With all finite-value rewrites in place, the target inequality reduces to the corresponding
  -- real inequality.
  rw [show (f.toEReal + g) y = (f.toEReal + g) (x + t • (p - x)) by rfl] at hFy
  rw [hFy, hFx, hS_value, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr htotal

/-- at a feasible search minimizer, the generalized conditional-gradient
norm is represented by the explicit real gap formula. -/
lemma generalized_conditional_gradient_norm_eq_coe_gap_real_of_mem_argmin
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g) (hpdom : p ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    generalized_conditional_gradient_norm f g x =
      (((inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal : ℝ)) : EReal) := by
  -- First rewrite the norm by the maximizing gap value at the chosen minimizer.
  rw [generalized_conditional_gradient_norm_eq_of_mem_argmin hp,
    generalized_conditional_gradient_gap_objective_apply]
  have hgx :
      (((g x).toReal : ℝ) : EReal) = g x :=
    EReal.coe_toReal (mem_effective_domain.mp hx).ne (hg_ne_bot x)
  have hgp :
      (((g p).toReal : ℝ) : EReal) = g p :=
    EReal.coe_toReal (mem_effective_domain.mp hpdom).ne (hg_ne_bot p)
  -- The gap value is then a cast of the displayed real expression.
  have hgap :
      (((inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal : ℝ)) : EReal) =
        ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p := by
    rw [EReal.coe_sub, EReal.coe_add, hgx, hgp]
  exact hgap.symm

/-- the real-valued generalized conditional-gradient gap formula is the
`toReal` image of the canonical norm at a feasible minimizer. -/
lemma generalized_conditional_gradient_norm_toReal_eq_gap_real_of_mem_argmin
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g) (hpdom : p ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    (generalized_conditional_gradient_norm f g x).toReal =
      inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal := by
  -- Apply `toReal` to the finite `EReal` representation from the previous helper.
  rw [generalized_conditional_gradient_norm_eq_coe_gap_real_of_mem_argmin
    hg_ne_bot hx hpdom hp]
  simpa using
    EReal.toReal_coe (inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal)

/-- at a feasible argmin point, the generalized conditional-gradient norm
is the coercion of its real `toReal` value. -/
lemma generalized_conditional_gradient_norm_eq_coe_toReal_of_mem_argmin
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g) (hpdom : p ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    generalized_conditional_gradient_norm f g x = (((generalized_conditional_gradient_norm f g x).toReal : ℝ) : EReal) := by
  -- Rewrite the norm by the explicit finite real gap formula, then read that formula back as a
  -- coercion of its `toReal`.
  rw [generalized_conditional_gradient_norm_eq_coe_gap_real_of_mem_argmin
    hg_ne_bot hx hpdom hp]
  exact (EReal.coe_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).symm

/-- argmin membership implies the real-valued linearized subproblem at `p`
is no larger than the comparison value at the base point `x`. -/
lemma generalized_conditional_gradient_subproblem_toReal_le_of_mem_argmin
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    inner ℝ (∇ f x) p + (g p).toReal ≤ inner ℝ (∇ f x) x + (g x).toReal := by
  -- Compare the minimizing value at `p` with the feasible comparison point `x`, then rewrite
  -- both finite `EReal` values as real coercions.
  have hpdom :
      p ∈ effective_domain g :=
    generalized_conditional_gradient_argmin_mem_effective_domain hx hp
  have hmin :
      generalized_conditional_gradient_subproblem f g x p ≤
        generalized_conditional_gradient_subproblem f g x x := by
    exact (isMinOn_univ_iff.mp (mem_generalized_conditional_gradient_argmin_iff.mp hp)) x
  have hgp :
      (((g p).toReal : ℝ) : EReal) = g p :=
    EReal.coe_toReal (mem_effective_domain.mp hpdom).ne (hg_ne_bot p)
  have hgx :
      (((g x).toReal : ℝ) : EReal) = g x :=
    EReal.coe_toReal (mem_effective_domain.mp hx).ne (hg_ne_bot x)
  have hleft :
      generalized_conditional_gradient_subproblem f g x p =
        (((inner ℝ (∇ f x) p + (g p).toReal : ℝ)) : EReal) := by
    rw [generalized_conditional_gradient_subproblem_apply, ← hgp, real_inner_comm]
    simpa using (EReal.coe_add (inner ℝ (∇ f x) p) (g p).toReal).symm
  have hright :
      generalized_conditional_gradient_subproblem f g x x =
        (((inner ℝ (∇ f x) x + (g x).toReal : ℝ)) : EReal) := by
    rw [generalized_conditional_gradient_subproblem_apply, ← hgx, real_inner_comm]
    simpa using (EReal.coe_add (inner ℝ (∇ f x) x) (g x).toReal).symm
  rw [hleft, hright] at hmin
  exact_mod_cast hmin

/-- the generalized conditional-gradient norm is nonnegative at every
feasible argmin point. -/
lemma generalized_conditional_gradient_norm_toReal_nonneg_of_mem_argmin
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    0 ≤ (generalized_conditional_gradient_norm f g x).toReal := by
  -- Compare the minimizing subproblem value with the base point, then rewrite the resulting real
  -- inequality as the explicit finite gap formula for `generalized_conditional_gradient_norm f g x`.
  have hpdom :
      p ∈ effective_domain g :=
    generalized_conditional_gradient_argmin_mem_effective_domain hx hp
  have hsub :
      inner ℝ (∇ f x) p + (g p).toReal ≤ inner ℝ (∇ f x) x + (g x).toReal :=
    generalized_conditional_gradient_subproblem_toReal_le_of_mem_argmin
      hg_ne_bot hx hp
  have hgap_nonneg :
      0 ≤ inner ℝ (∇ f x) (x - p) + (g x).toReal - (g p).toReal := by
    rw [inner_sub_right]
    linarith
  rw [generalized_conditional_gradient_norm_toReal_eq_gap_real_of_mem_argmin
    hg_ne_bot hx hpdom hp]
  exact hgap_nonneg

-- Local declaration justification (source-local notation): canonical objective abbreviation avoids unavailable source notation.
local notation "F" => (f.toEReal + g)

/-- A real-valued conditional-gradient descent consequence obtained by normalizing the objective and
gap terms at feasible points. -/
lemma generalized_conditional_gradient_fundamental_inequality_toReal
    {Lf : NNReal}
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    (hg_convex : is_convex_function g)
    (hf_smooth_on_effective_domain_g : is_l_smooth_on f (effective_domain g) Lf)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (F (x + α • (p - x))).toReal ≤
      (F x).toReal - α * (generalized_conditional_gradient_norm f g x).toReal +
        (((α ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖p - x‖ ^ (2 : ℕ)) := by
  -- Route correction: normalize the `EReal` one-step estimate from Lemma 13.7 before the scalar
  -- case split, so the adaptive proof only manipulates real inequalities.
  have hpdom :
      p ∈ effective_domain g :=
    generalized_conditional_gradient_argmin_mem_effective_domain hx hp
  have htrial_dom :
      x + α • (p - x) ∈ effective_domain g :=
    conditional_gradient_trial_mem_effective_domain_of_mem_Icc
      hg_convex hx hpdom hα
  have hfund :
      F (x + α • (p - x)) ≤
        F x - (α : EReal) * generalized_conditional_gradient_norm f g x +
          ((((α ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖p - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      (generalized_conditional_gradient_fundamental_inequality
        hg_ne_bot hg_convex hf_smooth_on_effective_domain_g hx hp hα)
  rw [conditional_gradient_objective_eq_coe_toReal_of_mem_effective_domain
      hg_ne_bot htrial_dom,
    conditional_gradient_objective_eq_coe_toReal_of_mem_effective_domain
      hg_ne_bot hx,
    generalized_conditional_gradient_norm_eq_coe_toReal_of_mem_argmin
      hg_ne_bot hx hpdom hp,
    ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add] at hfund
  exact_mod_cast hfund

/-- A real-valued conditional-gradient descent consequence: the adaptive trial point
`x + s (p - x)` with
`s = conditional_gradient_adaptive_stepsize (generalized_conditional_gradient_norm f g x).toReal Lf x p`
satisfies the textbook sufficient-decrease bound. -/
theorem generalized_conditional_gradient_adaptive_trial_sufficient_decrease
    {Lf : NNReal}
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    (hg_convex : is_convex_function g)
    (hf_smooth_on_effective_domain_g : is_l_smooth_on f (effective_domain g) Lf)
    {Ω : ℝ}
    (hΩ : ∀ u ∈ effective_domain g, ∀ v ∈ effective_domain g, ‖u - v‖ ≤ Ω)
    {x p : E} (hx : x ∈ effective_domain g)
    (hp : p ∈ generalized_conditional_gradient_argmin f g x) :
    let s := conditional_gradient_adaptive_stepsize (generalized_conditional_gradient_norm f g x).toReal Lf x p
    F x - F (x + s • (p - x)) ≥
      ((1 / 2 : ℝ) *
          min ((generalized_conditional_gradient_norm f g x).toReal)
            ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) : EReal) := by
  -- Route correction: follow the textbook proof literally. Evaluate Lemma 13.7 at the adaptive
  -- trial scalar, split on the adaptive definition, and then insert the diameter bound.
  dsimp
  have hpdom :
      p ∈ effective_domain g :=
    generalized_conditional_gradient_argmin_mem_effective_domain hx hp
  have hS_nonneg :
      0 ≤ (generalized_conditional_gradient_norm f g x).toReal :=
    generalized_conditional_gradient_norm_toReal_nonneg_of_mem_argmin
      hg_ne_bot hx hp
  set s : ℝ := conditional_gradient_adaptive_stepsize (generalized_conditional_gradient_norm f g x).toReal Lf x p with hs
  have hs_mem :
      s ∈ Set.Icc (0 : ℝ) 1 := by
    -- The adaptive scalar is an admissible comparison point on `[0, 1]`.
    rw [hs]
    exact conditional_gradient_adaptive_stepsize_mem_Icc
      hS_nonneg Lf x p
  have htrial_dom :
      x + s • (p - x) ∈ effective_domain g :=
    conditional_gradient_trial_mem_effective_domain_of_mem_Icc
      hg_convex hx hpdom hs_mem
  have hfund :
      (F (x + s • (p - x))).toReal ≤
        (F x).toReal - s * (generalized_conditional_gradient_norm f g x).toReal +
          (((s ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖p - x‖ ^ (2 : ℕ)) := by
    -- This is equation (13.8) after normalizing all finite `EReal` values to reals.
    simpa [hs] using
      generalized_conditional_gradient_fundamental_inequality_toReal
        hg_ne_bot hg_convex hf_smooth_on_effective_domain_g hx hp hs_mem
  have hmodel :
      s * (generalized_conditional_gradient_norm f g x).toReal -
          (((s ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖p - x‖ ^ (2 : ℕ)) ≤
        (F x).toReal - (F (x + s • (p - x))).toReal := by
    -- Rearranging the real one-step inequality isolates the decrease term on the right.
    linarith
  have htarget_real :
      (1 / 2 : ℝ) *
          min ((generalized_conditional_gradient_norm f g x).toReal)
            ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) ≤
        (F x).toReal - (F (x + s • (p - x))).toReal := by
    by_cases hdeg : ‖p - x‖ = 0 ∨ Lf = 0
    · rcases hdeg with hnorm | hLf
      · -- If `p = x`, the trial point is `x` itself and the generalized gap vanishes.
        have hpx : p = x := by
          exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
        have hs_eq : s = 1 := by
          rw [hs]
          simp [conditional_gradient_adaptive_stepsize, hnorm]
        have hgap_zero :
            (generalized_conditional_gradient_norm f g x).toReal = 0 := by
          rw [generalized_conditional_gradient_norm_toReal_eq_gap_real_of_mem_argmin
            hg_ne_bot hx hpdom hp, hpx]
          simp
        have htrial_eq :
            x + s • (p - x) = x := by
          rw [hs_eq, hpx]
          simp
        simp [hgap_zero, htrial_eq]
      · -- If `L_f = 0`, the second term in the textbook minimum is zero, so nonnegativity
        -- of the decrease is enough.
        have hs_eq : s = 1 := by
          rw [hs]
          simp [conditional_gradient_adaptive_stepsize, hLf]
        have htarget_zero :
            (1 / 2 : ℝ) *
                min ((generalized_conditional_gradient_norm f g x).toReal)
                  ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) = 0 := by
          simp [hLf, hS_nonneg]
        rw [htarget_zero]
        have hdecrease_nonneg :
            0 ≤ (F x).toReal - (F (x + s • (p - x))).toReal := by
          have htrial_le_gap :
              (F (x + s • (p - x))).toReal ≤ (F x).toReal - (generalized_conditional_gradient_norm f g x).toReal := by
            simpa [hs_eq, hLf] using hfund
          have htrial_le :
              (F (x + s • (p - x))).toReal ≤ (F x).toReal := by
            linarith [htrial_le_gap, hS_nonneg]
          linarith
        exact hdecrease_nonneg
    · have hp_ne : p ≠ x := by
        intro hpx
        exact hdeg (Or.inl (by simpa [hpx]))
      have hLf_ne : Lf ≠ 0 := by
        intro hLf
        exact hdeg (Or.inr hLf)
      have hLf_pos : 0 < (Lf : ℝ) := by
        exact_mod_cast (show (0 : NNReal) < Lf from pos_iff_ne_zero.mpr hLf_ne)
      have hnorm_ne : ‖p - x‖ ≠ 0 := by
        intro hnorm
        exact hdeg (Or.inl hnorm)
      have hnorm_pos : 0 < ‖p - x‖ := by
        exact lt_of_le_of_ne (norm_nonneg (p - x)) hnorm_ne.symm
      have hden_pos :
          0 < (Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ) := by
        exact mul_pos hLf_pos (pow_pos hnorm_pos _)
      have hs_eq :
          s = min (1 : ℝ)
            ((generalized_conditional_gradient_norm f g x).toReal / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ))) := by
        rw [hs]
        exact conditional_gradient_adaptive_stepsize_of_ne
          (generalized_conditional_gradient_norm f g x).toReal hp_ne hLf_ne
      by_cases hratio :
          (generalized_conditional_gradient_norm f g x).toReal / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ)) ≤ 1
      · -- On the clipped-ratio branch, the textbook estimate is the quadratic one.
        have hs_ratio :
            s = (generalized_conditional_gradient_norm f g x).toReal / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ)) := by
          rw [hs_eq, min_eq_right hratio]
        have hcase_norm :
            (1 / 2 : ℝ) *
                ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) /
                  ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ))) ≤
              (F x).toReal - (F (x + s • (p - x))).toReal := by
          have hcore :
              (1 / 2 : ℝ) *
                  ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) /
                    ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ))) =
                s * (generalized_conditional_gradient_norm f g x).toReal -
                  (((s ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖p - x‖ ^ (2 : ℕ)) := by
            rw [hs_ratio]
            field_simp [hden_pos.ne']
            ring
          rw [hcore]
          exact hmodel
        have hΩ_nonneg : 0 ≤ Ω := by
          simpa using hΩ x hx x hx
        have hnorm_le : ‖p - x‖ ≤ Ω := by
          simpa [norm_sub_rev] using hΩ x hx p hpdom
        have hsq_le :
            ‖p - x‖ ^ (2 : ℕ) ≤ Ω ^ (2 : ℕ) := by
          nlinarith [hnorm_le, norm_nonneg (p - x), hΩ_nonneg]
        have hden_le :
            (Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ) ≤ (Lf : ℝ) * Ω ^ (2 : ℕ) := by
          exact mul_le_mul_of_nonneg_left hsq_le hLf_pos.le
        have hquad_compare :
            (generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ)) ≤
              (generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) /
                ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ)) := by
          exact div_le_div_of_nonneg_left
            (sq_nonneg ((generalized_conditional_gradient_norm f g x).toReal)) hden_pos hden_le
        have htarget_le_quad :
            (1 / 2 : ℝ) *
                min ((generalized_conditional_gradient_norm f g x).toReal)
                  ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) ≤
              (1 / 2 : ℝ) *
                ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) := by
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        have hquad_bound :
            (1 / 2 : ℝ) *
                ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) ≤
              (F x).toReal - (F (x + s • (p - x))).toReal := by
          exact le_trans
            (mul_le_mul_of_nonneg_left hquad_compare (by norm_num))
            hcase_norm
        exact le_trans htarget_le_quad hquad_bound
      · -- On the branch `ratio ≥ 1`, the textbook estimate is the linear one.
        have hratio_ge :
            1 ≤ (generalized_conditional_gradient_norm f g x).toReal / ((Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ)) := by
          linarith
        have hs_one : s = 1 := by
          rw [hs_eq, min_eq_left hratio_ge]
        have hden_le_gap :
            (Lf : ℝ) * ‖p - x‖ ^ (2 : ℕ) ≤ (generalized_conditional_gradient_norm f g x).toReal := by
          exact (one_le_div₀ hden_pos).mp hratio_ge
        have hlinear_bound :
            (1 / 2 : ℝ) * (generalized_conditional_gradient_norm f g x).toReal ≤
              (F x).toReal - (F (x + s • (p - x))).toReal := by
          have hstep_bound :
              (generalized_conditional_gradient_norm f g x).toReal -
                  (((1 ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖p - x‖ ^ (2 : ℕ)) ≤
                (F x).toReal - (F (x + s • (p - x))).toReal := by
            simpa [hs_one] using hmodel
          have hhalf_le :
              (1 / 2 : ℝ) * (generalized_conditional_gradient_norm f g x).toReal ≤
                (generalized_conditional_gradient_norm f g x).toReal -
                  (((1 ^ (2 : ℕ) * (Lf : ℝ)) / 2) * ‖p - x‖ ^ (2 : ℕ)) := by
            nlinarith
          exact le_trans hhalf_le hstep_bound
        have htarget_le_linear :
            (1 / 2 : ℝ) *
                min ((generalized_conditional_gradient_norm f g x).toReal)
                  ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) ≤
              (1 / 2 : ℝ) * (generalized_conditional_gradient_norm f g x).toReal := by
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
        exact le_trans htarget_le_linear hlinear_bound
  -- Convert the real sufficient-decrease estimate back to the `EReal` statement.
  have hdecrease_ereal :
      (((F x).toReal - (F (x + s • (p - x))).toReal : ℝ) : EReal) ≥
        ((1 / 2 : ℝ) *
            min ((generalized_conditional_gradient_norm f g x).toReal)
              ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) : EReal) := by
    exact_mod_cast htarget_real
  let Fx : ℝ := (F x).toReal
  let Ftrial : ℝ := (F (x + s • (p - x))).toReal
  have hFx :
      F x = ((Fx : ℝ) : EReal) := by
    dsimp [Fx]
    exact conditional_gradient_objective_eq_coe_toReal_of_mem_effective_domain hg_ne_bot hx
  have hFtrial :
      F (x + s • (p - x)) = ((Ftrial : ℝ) : EReal) := by
    dsimp [Ftrial]
    exact conditional_gradient_objective_eq_coe_toReal_of_mem_effective_domain hg_ne_bot htrial_dom
  calc
    F x - F (x + s • (p - x)) =
        (((Fx : ℝ) : EReal) - ((Ftrial : ℝ) : EReal)) := by
          rw [hFx, hFtrial]
    _ = (((Fx - Ftrial : ℝ)) : EReal) := by
          simpa using (EReal.coe_sub Fx Ftrial).symm
    _ ≥
        ((1 / 2 : ℝ) *
            min ((generalized_conditional_gradient_norm f g x).toReal)
              ((generalized_conditional_gradient_norm f g x).toReal ^ (2 : ℕ) / ((Lf : ℝ) * Ω ^ (2 : ℕ))) : EReal) :=
        by simpa [Fx, Ftrial] using hdecrease_ereal

end

end
