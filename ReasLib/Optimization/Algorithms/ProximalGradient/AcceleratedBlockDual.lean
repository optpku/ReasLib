/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.AcceleratedDual
public import ReasLib.Optimization.Proximal.Separable

/-!
# Fast dual block proximal gradient

For a strongly convex primal term with modulus `σ` and `p` dual blocks, the parameter
`p / σ` bounds the Lipschitz constant of the smooth dual term induced by the diagonal map.
A fast trajectory forms a primal maximizer from the extrapolated blocks, updates each
dual block by a proximal condition, and applies the accelerated momentum recurrence.
Separability assembles the coordinate updates into a single proximal step on the product space.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

universe u

open scoped BigOperators

noncomputable section

section

variable {p : ℕ+}

/-- The positive block dual proximal-gradient parameter for `p` blocks and positive `σ` is
`p / σ`. -/
def dual_block_proximal_gradient_stepsize (p : ℕ+) (σ : PosReal) : PosReal :=
  (⟨(p : ℝ), show (0 : ℝ) < (p : ℝ) from Nat.cast_pos.mpr p.2⟩ : PosReal) / σ

/-- The real value of the positive block parameter is `p / σ`. -/
@[simp, norm_cast] theorem dual_block_proximal_gradient_stepsize_coe
    (σ : PosReal) :
    ((dual_block_proximal_gradient_stepsize p σ : PosReal) : ℝ) = (p : ℝ) / (σ : ℝ) :=
  rfl

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : ℕ+}
variable (E)

/-- The positive block parameter `p / σ` bounds the dual smoothness constant of the diagonal
duplication operator on every real normed space, including subsingleton spaces. -/
theorem dual_block_proximal_gradient_stepsize_parameter_lower_bound
    (p : ℕ+) (σ : PosReal) :
    dual_based_proximal_gradient_dual_lipschitz_constant
        (dual_block_duplication E p) σ ≤
      ((dual_block_proximal_gradient_stepsize p σ : PosReal) : ℝ) := by
  have hp_nonneg : 0 ≤ (p : ℝ) := by
    exact_mod_cast Nat.zero_le (p : ℕ)
  have hnorm : ‖dual_block_duplication E p‖ ≤ Real.sqrt (p : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_
    intro z
    exact le_of_eq (dual_block_duplication_norm_apply (p : ℕ) z)
  have hsq : ‖dual_block_duplication E p‖ ^ (2 : ℕ) ≤ (p : ℝ) := by
    calc
      ‖dual_block_duplication E p‖ ^ (2 : ℕ) ≤ (Real.sqrt (p : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (p : ℝ) := Real.sq_sqrt hp_nonneg
  rw [dual_based_proximal_gradient_dual_lipschitz_constant_eq,
    dual_block_proximal_gradient_stepsize_coe]
  exact div_le_div_of_nonneg_right hsq (le_of_lt σ.2)

/-- The quotient `p / σ`, equipped with its smoothness bound, is an admissible constant
parameter for the diagonal duplication operator. -/
abbrev dual_block_proximal_gradient_stepsize_parameter
    (p : ℕ+) (σ : PosReal) :
    DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) σ :=
  ⟨dual_block_proximal_gradient_stepsize p σ,
    dual_block_proximal_gradient_stepsize_parameter_lower_bound E p σ⟩

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a strictly positive block count
`p : ℕ+`, the sequences
`(u^k, y^k, w^k, t_k)` follow the fast dual block
proximal-gradient method when `y⁰ = w⁰ = y0`, `t₀ = 1`, each `u^k` realizes the step-(a) argmax,
each block `y_i^(k+1)` satisfies the one-block primal proximal condition,
the scalar sequence satisfies `t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`, and the extrapolated blocks
satisfy the textbook momentum recursion, recorded in the equivalent public form `w¹ = y¹` and
`w^(k+2) = y^(k+2) + ((t_(k+1) - 1) / t_(k+2)) (y^(k+2) - y^(k+1))`. -/
class IsFastDualBlockProximalGradientPrimalTrajectory
    {p : ℕ+}
    (f : E → EReal) (g : Fin p → E → EReal) (σ : PosReal)
    (y0 : Fin p → E) (u : ℕ → E) (y w : ℕ → Fin p → E) (t : ℕ → ℝ) : Prop where
  /-- The initial block dual iterate is the prescribed point `y0`. -/
  y_zero : y 0 = y0
  /-- The extrapolated block sequence starts from the same prescribed point `y0`. -/
  w_zero : w 0 = y0
  /-- The acceleration parameter is initialized by `t₀ = 1`. -/
  t_zero : t 0 = 1
  /-- At each step, `u^k` realizes the step-(a) primal argmax at the current extrapolated block
  vector `w^k`. -/
  primal_step (k : ℕ) :
    u k ∈ dual_proximal_gradient_primal_x_argmax f LinearMap.id (∑ i : Fin p, w k i)
  /-- At each step and for each block `i`, the next coordinate `y_i^(k+1)` satisfies the
  one-block proximal update specialized to `A = LinearMap.id`, based at `(u^k, w_i^k)` and
  stepsize `p / σ`. -/
  dual_step (k : ℕ) (i : Fin p) :
    y (k + 1) i ∈
      dual_proximal_gradient_primal_y_step
        (g i)
        LinearMap.id
        (u k)
        (w k i)
        (dual_block_proximal_gradient_stepsize p σ)
  /-- The acceleration scalars satisfy the FISTA momentum recursion. -/
  acceleration_step (k : ℕ) :
    t (k + 1) = fista_momentum_update (t k)
  /-- The first extrapolated block iterate is recorded explicitly as `w¹ = y¹`. -/
  first_momentum_step : w 1 = y 1
  /-- For every `k`, the later extrapolated block iterates satisfy the shifted textbook momentum
  recursion. -/
  momentum_step (k : ℕ) :
    w (k + 2) =
      y (k + 2) + ((t (k + 1) - 1) / t (k + 2)) • (y (k + 2) - y (k + 1))

variable {p : ℕ+}
variable {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
variable {y0 : Fin p → E} {u : ℕ → E} {y w : ℕ → Fin p → E} {t : ℕ → ℝ}

-- The companion statements below inherit the same strictly positive block count `p : ℕ+`.

/-- The acceleration field of a fast dual block proximal-gradient primal trajectory expands to the
textbook scalar formula
`t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`. -/
theorem IsFastDualBlockProximalGradientPrimalTrajectory.acceleration_step_formula
    (h : IsFastDualBlockProximalGradientPrimalTrajectory f g σ y0 u y w t)
    (k : ℕ) :
    t (k + 1) = (1 + Real.sqrt (1 + 4 * (t k) ^ (2 : ℕ))) / 2 := by
  simpa [fista_momentum_update_eq] using h.acceleration_step k

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {g : Fin n → E → EReal} {L : PosReal}

/-- Coordinatewise primal proximal updates with a common positive parameter assemble into
the primal proximal update for the separable sum and diagonal duplication operator. -/
theorem mem_dual_primal_y_step_of_coordinatewise_block_steps
    {x : E} {v yNext : Fin n → E}
    (hyNext : ∀ i,
      yNext i ∈
        dual_proximal_gradient_primal_y_step
          (g i)
          LinearMap.id
          x
          (v i)
          L) :
    WithLp.toLp 2 yNext ∈
      dual_proximal_gradient_primal_y_step
        (PiLp.separableSum g)
        (dual_block_duplication E n).toLinearMap
        x
        (WithLp.toLp 2 v)
        L := by
  classical
  -- Extract the coordinate proximal witnesses from the block step memberships.
  choose q hq_mem hq_eq using
    (fun i ↦ (mem_dual_proximal_gradient_primal_y_step_iff.mp (hyNext i)))
  rw [mem_dual_proximal_gradient_primal_y_step_iff]
  refine ⟨WithLp.toLp 2 q, ?_, ?_⟩
  · -- Assemble the coordinate proximal witnesses into a global separable proximal witness.
    have hq_mem_global :
        WithLp.toLp 2 q ∈
          prox[PiLp.separableSum (fun i ↦ (((L : PosReal) : EReal) • g i))]
            (WithLp.toLp 2 (fun i ↦ x - (L : ℝ) • v i)) :=
      mem_prox_separableSum_of_coordinatewise
        (fun i ↦ by simpa [LinearMap.id_apply] using hq_mem i)
    have hdup :
        (dual_block_duplication E n).toLinearMap x = WithLp.toLp 2 (fun _ : Fin n ↦ x) := by
      ext i
      simp
    have hL_nonneg : (0 : EReal) ≤ (L : EReal) := by
      exact_mod_cast (le_of_lt L.2 : (0 : ℝ) ≤ (L : ℝ))
    -- Rewrite the witness using scaling compatibility of the separable sum.
    rw [hdup, PiLp.smul_separableSum g (L : EReal) hL_nonneg (by simp)]
    simpa [WithLp.toLp_sub, WithLp.toLp_smul] using! hq_mem_global
  · -- Transport the coordinate affine update equalities through `WithLp.toLp 2`.
    ext i
    simpa [dual_block_duplication_apply] using hq_eq i

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {p : ℕ+}
variable {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
variable {y0 : Fin p → E} {u : ℕ → E} {y w : ℕ → Fin p → E} {t : ℕ → ℝ}

/-- A fast dual block trajectory yields an accelerated dual proximal-gradient primal trajectory
on the finite block L² product, with
nonsmooth term `PiLp.separableSum g`, duplication operator `dual_block_duplication E p`, and
constant parameter `p / σ`. -/
theorem IsFastDualBlockProximalGradientPrimalTrajectory.toFastDualProximalGradientPrimalTrajectory
    (h : IsFastDualBlockProximalGradientPrimalTrajectory f g σ y0 u y w t) :
    IsFastDualProximalGradientPrimalTrajectory
      f (PiLp.separableSum g) (dual_block_duplication E p).toLinearMap σ
      (dual_block_proximal_gradient_stepsize_parameter E p σ)
      (WithLp.toLp 2 y0)
      u
      (fun k ↦ WithLp.toLp 2 (y k))
      (fun k ↦ WithLp.toLp 2 (w k))
      t := by
  refine
    { y_zero := ?_
      w_zero := ?_
      t_zero := h.t_zero
      primal_step := ?_
      dual_step := ?_
      acceleration_step := h.acceleration_step
      momentum_step := ?_ }
  · -- Transport the initial block iterate to the duplicated `PiLp` model.
    simpa using congrArg (WithLp.toLp 2) h.y_zero
  · -- Transport the initial extrapolated block iterate in the same way.
    simpa using congrArg (WithLp.toLp 2) h.w_zero
  · intro k
    -- Reuse the existing argmax bridge instead of unfolding the duplication operator locally.
    exact (mem_dual_primal_x_argmax_duplication_iff).2 (h.primal_step k)
  · intro k
    -- Assemble the coordinatewise block updates into the global duplicated-model proximal step.
    simpa using
      mem_dual_primal_y_step_of_coordinatewise_block_steps
        (g := g) (L := dual_block_proximal_gradient_stepsize p σ) (x := u k) (v := w k) (yNext := y (k + 1))
        (fun i ↦ h.dual_step k i)
  · -- Recover the canonical momentum clause from the corrected shifted formulation.
    have hshifted :
        WithLp.toLp 2 (w 1) = WithLp.toLp 2 (y 1) ∧
          ∀ k : ℕ,
            WithLp.toLp 2 (w (k + 2)) =
              WithLp.toLp 2 (y (k + 2)) +
                ((t (k + 1) - 1) / t (k + 2)) •
                  (WithLp.toLp 2 (y (k + 2)) - WithLp.toLp 2 (y (k + 1))) := by
      refine ⟨?_, ?_⟩
      · -- The explicit `w¹ = y¹` field transports directly through `WithLp.toLp 2`.
        simpa using congrArg (WithLp.toLp 2) h.first_momentum_step
      · intro k
        -- The shifted successor identity becomes the canonical product-space momentum update
        -- after rewriting `WithLp.toLp` across addition, subtraction, and scalar multiplication.
        simpa [WithLp.toLp_add, WithLp.toLp_sub, WithLp.toLp_smul] using
          congrArg (WithLp.toLp 2) (h.momentum_step k)
    exact
      ((IsFastDualProximalGradientPrimalTrajectory.sourceMomentum_iff_shifted
          (y := fun k ↦ WithLp.toLp 2 (y k))
          (w := fun k ↦ WithLp.toLp 2 (w k))
          (t := t)
          h.t_zero).2
        hshifted)

namespace IsFastDualBlockProximalGradientPrimalTrajectory

/-- A fast dual block trajectory canonically induces the accelerated dual trajectory on the
duplicated block-product model. -/
instance instIsFastDualProximalGradientPrimalTrajectory
    [h : IsFastDualBlockProximalGradientPrimalTrajectory f g σ y0 u y w t] :
    IsFastDualProximalGradientPrimalTrajectory
      f (PiLp.separableSum g) (dual_block_duplication E p).toLinearMap σ
      (dual_block_proximal_gradient_stepsize_parameter E p σ)
      (WithLp.toLp 2 y0)
      u
      (fun k ↦ WithLp.toLp 2 (y k))
      (fun k ↦ WithLp.toLp 2 (w k))
      t :=
  h.toFastDualProximalGradientPrimalTrajectory

end IsFastDualBlockProximalGradientPrimalTrajectory

end
