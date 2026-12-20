/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration
public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import ReasLib.Data.Real.Positive
public import ReasLib.Analysis.InnerProductSpace.Quadratic
public import ReasLib.Order.Minimizer.EReal

/-!
# Quadratic curvature models for proximal gradient

A proximal-gradient step minimizes a model obtained by linearizing the
smooth term, keeping the extended-real penalty, and adding a positive
quadratic in the displacement. Completing the square relates the model
to the forward proximal objective by a positive scaling and an additive
constant. If the quadratic model upper-bounds the smooth term at the
successor, minimizing the model decreases the composite objective.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Euclidean prox-gradient curvature model at `x^k` with curvature parameter `L_k`. -/
def proximal_gradient_curvature_model (f g : E → EReal) (xk : E) (Lk : PosReal) : E → EReal :=
  fun x ↦
    ((f xk +
        ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal)) +
      g x) +
      (((((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) : ℝ) : EReal)

-- Proof sketch: unfold `proximal_gradient_curvature_model`; the statement is exactly the defining
-- formula of the Euclidean prox-gradient model.
/-- Evaluating `proximal_gradient_curvature_model f g xk Lk` at `x` expands to
`f(x^k) + ⟪∇ f(x^k), x - x^k⟫ + g(x) + (L_k / 2) ‖x - x^k‖²`. -/
@[simp] theorem proximal_gradient_curvature_model_apply
    (f g : E → EReal) (xk x : E) (Lk : PosReal) :
    proximal_gradient_curvature_model f g xk Lk x =
      ((f xk +
          ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal)) +
        g x) +
        (((((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) : ℝ) : EReal) :=
  rfl

/-- If `f` is differentiable at `xk` in the finite-domain sense, the forward proximal objective
is the curvature model scaled by `1 / Lk` plus a finite real constant independent of `x`. -/
lemma proximal_gradient_forward_objective_eq_scaled_curvature_model
    {f g : E → EReal} {xk : E} {Lk : PosReal}
    (hfxk : is_differentiable_at f xk) :
    ∃ c : ℝ, ∀ x,
      proximal_objective ((((1 / Lk : PosReal) : EReal) • g))
          (xk - (1 / (Lk : ℝ)) • ∇ (fun y ↦ (f y).toReal) xk) x =
        ((((1 / (Lk : ℝ)) : ℝ) : EReal) * proximal_gradient_curvature_model f g xk Lk x) +
          (c : EReal) := by
  let α : ℝ := 1 / (Lk : ℝ)
  let gradk : E := ∇ (fun y ↦ (f y).toReal) xk
  let c : ℝ := ((1 / 2 : ℝ) * ‖α • gradk‖ ^ (2 : ℕ)) - α * (f xk).toReal
  refine ⟨c, ?_⟩
  intro x
  have hxk_finite : xk ∈ finite_domain f := interior_subset hfxk.1
  have hxk_top : f xk ≠ ⊤ := (mem_finite_domain.mp hxk_finite).1.ne
  have hxk_bot : f xk ≠ ⊥ := (mem_finite_domain.mp hxk_finite).2
  have hxk_value : (((f xk).toReal : ℝ) : EReal) = f xk :=
    EReal.coe_toReal hxk_top hxk_bot
  have hLk_ne : (Lk : ℝ) ≠ 0 := ne_of_gt (PosReal.coe_pos Lk)
  have hscale : α * ((Lk : ℝ) / 2) = 1 / 2 := by
    calc
      α * ((Lk : ℝ) / 2) = ((1 / (Lk : ℝ)) * (Lk : ℝ)) / 2 := by
        dsimp [α]
        ring
      _ = 1 / 2 := by
        rw [one_div, inv_mul_cancel₀ hLk_ne]
  have hquadratic :
      ((1 / 2 : ℝ) *
          (‖x - xk‖ ^ (2 : ℕ) + 2 * α * inner ℝ gradk (x - xk) + ‖α • gradk‖ ^ (2 : ℕ))) =
        (1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) +
          α * inner ℝ gradk (x - xk) +
          (1 / 2 : ℝ) * ‖α • gradk‖ ^ (2 : ℕ) := by
    ring
  have hreal :
      (1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) +
          α * inner ℝ gradk (x - xk) +
          (1 / 2 : ℝ) * ‖α • gradk‖ ^ (2 : ℕ) =
        α * ((f xk).toReal + inner ℝ gradk (x - xk) + ((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) + c := by
    -- Collect the `x`-dependent terms into the scaled curvature model and leave the remainder as
    -- the constant term `c`.
    have hquadratic_scale :
        (1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) =
          α * (((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) := by
      calc
        (1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) = (α * ((Lk : ℝ) / 2)) * ‖x - xk‖ ^ (2 : ℕ) := by
          rw [hscale]
        _ = α * (((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) := by
          ring
    rw [hquadratic_scale]
    dsimp [c]
    ring
  have hquadratic_ereal := congrArg (fun t : ℝ ↦ (t : EReal)) hquadratic
  have hreal_ereal := congrArg (fun t : ℝ ↦ (t : EReal)) hreal
  -- Rewrite the forward proximal objective and then match the remaining real terms.
  calc
    proximal_objective ((((1 / Lk : PosReal) : EReal) • g))
        (xk - (1 / (Lk : ℝ)) • ∇ (fun y ↦ (f y).toReal) xk) x =
      (((α : ℝ) : EReal) * g x) +
        ((((1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) +
            α * inner ℝ gradk (x - xk) +
            (1 / 2 : ℝ) * ‖α • gradk‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
      -- Expand the shifted quadratic penalty around the forward point.
      rw [proximal_objective_apply, Pi.smul_apply, smul_eq_mul,
        forward_shift_norm_sq_expansion xk x gradk α]
      exact congrArg (fun t : EReal ↦ (((α : ℝ) : EReal) * g x) + t) hquadratic_ereal
    _ =
      ((α : ℝ) : EReal) * g x +
        (((α * ((f xk).toReal + inner ℝ gradk (x - xk) +
            ((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) + c : ℝ) : EReal)) := by
      exact congrArg (fun t : EReal ↦ (((α : ℝ) : EReal) * g x) + t) hreal_ereal
    _ =
      ((((1 / (Lk : ℝ)) : ℝ) : EReal) * proximal_gradient_curvature_model f g xk Lk x) +
        (c : EReal) := by
      -- Rewrite the remaining real expression into the scaled curvature model.
      have hscale_nonneg : 0 ≤ ((((1 / (Lk : ℝ)) : ℝ) : EReal)) := by
        exact_mod_cast one_div_nonneg.mpr Lk.2.le
      have hscale_ne_top : ((((1 / (Lk : ℝ)) : ℝ) : EReal)) ≠ ⊤ := EReal.coe_ne_top _
      let scale : EReal := (((1 / (Lk : ℝ)) : ℝ) : EReal)
      let innerTerm : EReal := ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal)
      let quadTerm : EReal := (((((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) : ℝ) : EReal)
      simp [α, gradk, c, proximal_gradient_curvature_model_apply, hxk_value, EReal.coe_add,
        EReal.coe_mul, sub_eq_add_neg, scale, innerTerm, quadTerm]
      have hdistrib :
          scale * (f xk + innerTerm + g x + quadTerm) =
            scale * g x + scale * (f xk + innerTerm + quadTerm) := by
        calc
          scale * (f xk + innerTerm + g x + quadTerm) =
              scale * ((f xk + innerTerm + quadTerm) + g x) := by
            simp [add_assoc, add_left_comm, add_comm]
          _ = scale * (f xk + innerTerm + quadTerm) + scale * g x := by
            exact EReal.left_distrib_of_nonneg_of_ne_top hscale_nonneg hscale_ne_top _ _
          _ = scale * g x + scale * (f xk + innerTerm + quadTerm) := by
            simp [add_assoc, add_left_comm, add_comm]
      have hdistrib_explicit :
          ((((1 / (Lk : ℝ)) : ℝ) : EReal) *
              (f xk +
                ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal) +
                g x +
                (((((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) : ℝ) : EReal))) =
            ((((1 / (Lk : ℝ)) : ℝ) : EReal) * g x) +
              ((((1 / (Lk : ℝ)) : ℝ) : EReal) *
                (f xk +
                  ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal) +
                  (((((Lk : ℝ) / 2) * ‖x - xk‖ ^ (2 : ℕ)) : ℝ) : EReal))) := by
        simpa [scale, innerTerm, quadTerm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          hdistrib
      have hdistrib_target :
          ((((1 / (Lk : ℝ)) : ℝ) : EReal) *
              (f xk +
                ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x + -xk) : ℝ) : EReal) +
                g x +
                (((((Lk : ℝ) / 2) * ‖x + -xk‖ ^ (2 : ℕ)) : ℝ) : EReal))) =
            ((((1 / (Lk : ℝ)) : ℝ) : EReal) * g x) +
              ((((1 / (Lk : ℝ)) : ℝ) : EReal) *
                (f xk +
                  ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x + -xk) : ℝ) : EReal) +
                  (((((Lk : ℝ) / 2) * ‖x + -xk‖ ^ (2 : ℕ)) : ℝ) : EReal))) := by
        simpa [sub_eq_add_neg] using hdistrib_explicit
      let tail : EReal :=
        (((((1 / 2 : ℝ) * ‖(1 / (Lk : ℝ)) • ∇ (fun y ↦ (f y).toReal) xk‖ ^ (2 : ℕ)) : ℝ) :
          EReal)) + -(((((1 / (Lk : ℝ)) : ℝ) : EReal) * f xk))
      have htail :
          ((((1 / (Lk : ℝ)) : ℝ) : EReal) * g x) +
              ((((1 / (Lk : ℝ)) : ℝ) : EReal) *
                  (f xk +
                    ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x + -xk) : ℝ) : EReal) +
                    (((((Lk : ℝ) / 2) * ‖x + -xk‖ ^ (2 : ℕ)) : ℝ) : EReal))) +
                tail =
            ((((1 / (Lk : ℝ)) : ℝ) : EReal) *
                (f xk +
                  ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x + -xk) : ℝ) : EReal) +
                  g x +
                  (((((Lk : ℝ) / 2) * ‖x + -xk‖ ^ (2 : ℕ)) : ℝ) : EReal))) +
              tail := by
        simpa [add_assoc] using congrArg (fun t : EReal ↦ t + tail) hdistrib_target.symm
      simpa [tail, add_assoc] using htail

/-- If `f` is differentiable at `xk` in the finite-domain sense, a point belongs to the
proximal-gradient step with positive curvature `Lk` exactly when it globally minimizes
`x ↦ f(xk) + ⟪∇ f(xk), x - xk⟫ + g(x) + (Lk / 2) ‖x - xk‖²`. -/
theorem mem_proximal_gradient_step_iff_isMinOn_curvature_model
    {f g : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hfxk : is_differentiable_at f xk) :
    xNext ∈ proximal_gradient_step f g xk Lk ↔
      IsMinOn (proximal_gradient_curvature_model f g xk Lk) Set.univ xNext := by
  rcases proximal_gradient_forward_objective_eq_scaled_curvature_model
      (f := f) (g := g) (xk := xk) (Lk := Lk) hfxk with ⟨c, hobjective⟩
  -- Convert proximal-step membership to global minimization of the forward proximal objective.
  rw [mem_proximal_gradient_step_iff, mem_proximal_mapping_iff]
  -- Then remove the positive scalar and additive constant from the objective.
  exact
    isMinOn_univ_iff_of_pos_mul_add_const
      (z := xNext) (a := 1 / (Lk : ℝ)) (c := c) (one_div_pos.mpr Lk.2) hobjective

variable {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}

-- Proof sketch: use `is_proximal_gradient_trajectory_step` together with the canonical
-- curvature-model minimizer bridge to view `x (k + 1)` as a minimizer of the one-step
-- quadratic model at `x k`. Testing that minimizing property against `x k` bounds the curvature
-- model at `x (k + 1)` by `(f + g) (x k)`.
/-- Along a proximal-gradient trajectory, the one-step curvature model at `x^k` evaluated at the
realized successor iterate `x^(k+1)` is bounded above by the current composite objective
`(f + g)(x^k)`. -/
lemma proximal_gradient_curvature_model_next_le_current
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ)
    (hfxk : is_differentiable_at f (x k)) :
    proximal_gradient_curvature_model f g (x k) (L k) (x (k + 1)) ≤ (f + g) (x k) := by
  have hstep :
      x (k + 1) ∈ proximal_gradient_step f g (x k) (L k) :=
    (is_proximal_gradient_trajectory_step htraj k).2
  have hmin :
      IsMinOn (proximal_gradient_curvature_model f g (x k) (L k)) Set.univ (x (k + 1)) :=
    (mem_proximal_gradient_step_iff_isMinOn_curvature_model hfxk).1 hstep
  rw [isMinOn_univ_iff] at hmin
  simpa [Pi.add_apply, proximal_gradient_curvature_model_apply] using hmin (x k)

-- Proof sketch: use the upper-model hypothesis to bound `(f + g) (x^(k+1))` by the curvature model at
-- `x^(k+1)`, then apply the preceding minimizing-property comparison against `x^k`.
/-- If `x` is a proximal-gradient trajectory for `f + g`, `f` is differentiable at
`x^k` in the finite-domain sense, and the local quadratic upper model of `f` holds at the realized
successor iterate `x^(k+1)`, then the composite objective is monotone at that step:
`F(x^(k+1)) ≤ F(x^k)`, where `F = f + g`. -/
theorem composite_model_objective_monotone_of_upper_model
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ)
    (hfxk : is_differentiable_at f (x k))
    (hmodel :
      f (x (k + 1)) ≤
        (((f (x k)).toReal +
            inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) +
            ((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal)) :
    (f + g) (x (k + 1)) ≤ (f + g) (x k) := by
  have hxk_finite : x k ∈ finite_domain f := interior_subset hfxk.1
  have hfxk_top : f (x k) ≠ ⊤ := (mem_finite_domain.mp hxk_finite).1.ne
  have hfxk_bot : f (x k) ≠ ⊥ := (mem_finite_domain.mp hxk_finite).2
  have hfxk_value : (((f (x k)).toReal : ℝ) : EReal) = f (x k) :=
    EReal.coe_toReal hfxk_top hfxk_bot
  have hnext_le_model :
      (f + g) (x (k + 1)) ≤ proximal_gradient_curvature_model f g (x k) (L k) (x (k + 1)) := by
    rw [Pi.add_apply, proximal_gradient_curvature_model_apply]
    have hmodel' :
        f (x (k + 1)) ≤
          f (x k) +
            ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) : ℝ) : EReal) +
            ((((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      simpa [hfxk_value, add_assoc] using hmodel
    have hsum := add_le_add_right hmodel' (g (x (k + 1)))
    simpa [add_assoc, add_left_comm, add_comm] using hsum
  exact le_trans hnext_le_model (proximal_gradient_curvature_model_next_le_current htraj k hfxk)

end

section

variable {E : Type u} [NormedAddCommGroup E]
variable {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal}

-- Proof sketch: the correction term in the descent inequality is nonnegative because `L k > 0`
-- by definition of `PosReal` and squared norms are nonnegative. Dropping this term gives the
-- monotonicity of the composite objective values.
/-- For positive curvature, the quadratic correction term in a descent estimate is nonnegative. -/
lemma proximal_gradient_quadratic_term_nonneg (k : ℕ) :
    0 ≤ ((((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  -- Positivity of the stepsize and of squared norms gives positivity of the real coefficient.
  have hL_half_nonneg : 0 ≤ (L k : ℝ) / 2 := by
    have hL_pos : 0 < (L k : ℝ) := PosReal.coe_pos (L k)
    linarith
  have hsq_nonneg : 0 ≤ ‖x (k + 1) - x k‖ ^ (2 : ℕ) := by
    exact sq_nonneg ‖x (k + 1) - x k‖
  exact_mod_cast mul_nonneg hL_half_nonneg hsq_nonneg

/-- A quadratic descent bound for one proximal-gradient step implies monotonicity of the composite
objective at that step. -/
theorem composite_model_objective_monotone_of_descent_ineq
    {k : ℕ}
    (hdescent :
      (f + g) (x (k + 1)) +
          ((((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        (f + g) (x k)) :
    (f + g) (x (k + 1)) ≤ (f + g) (x k) := by
  -- First insert the nonnegative correction term on the left-hand side.
  have hleft :
      (f + g) (x (k + 1)) ≤
        (f + g) (x (k + 1)) +
          ((((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    exact le_add_of_nonneg_right (proximal_gradient_quadratic_term_nonneg k)
  -- Then compose with the assumed descent estimate.
  exact le_trans hleft hdescent

end
