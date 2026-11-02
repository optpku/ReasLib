import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Proposition_12_8.Duplication
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_13
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_4
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Algorithm_12_13.Comparison
import ReasLib.MergeRecovery.PrivateAccess

universe u

open scoped BigOperators

noncomputable section

section

variable {p : ℕ+}

/- Algorithm 12.13 is `source-facing`: it gives the accelerated primal-representation dual block
proximal-gradient method for the finite-sum problem
`min_x {f x + ∑ i, g_i x}`.

Domain sampling against the nearby project owners identifies:
- `dual_proximal_gradient_primal_x_argmax` from Algorithm 12.2 as the canonical owner for the
  step-(a) primal argmax surface, specialized here to `A = LinearMap.id` and the aggregated block
  variable `∑ i, w_i`;
- `dual_proximal_gradient_primal_y_step` from Algorithm 12.2 as the canonical owner for the
  one-block proximal update, specialized here to `A = LinearMap.id` and the block stepsize
  `p / σ`;
- `fista_momentum_update` from Algorithm 10.13 as the canonical owner for the scalar recursion
  `t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`;
- `IsFastDualProximalGradientPrimalTrajectory` from Algorithm 12.4 as the `core/canonical`
  accelerated owner after specializing the nonsmooth term to `PiLp.separableSum g` on the block
  Hilbert product and the linear map to the canonical duplication operator from Proposition 12.8.

The primitive data are therefore the explicit sequences `u`, `y`, `w`, and `t`, together with the
coordinatewise Chapter 12 one-block proximal memberships and the momentum recursion. The
source-facing class below keeps the simultaneous block update visible, while a separate bridge
connects it to the Chapter 12.4 accelerated owner. -/

/- The effective dual-proximal stepsize in Algorithm 12.13 is the positive scalar `p / σ`. -/
end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : ℕ+}
variable (E)

/- The block stepsize `p / σ` is an admissible Chapter 12.1 constant parameter for the diagonal
duplication operator. In the nontrivial case this is exactly Proposition 12.8; in the
subsingleton case the duplication map is zero, so the lower bound is automatic. -/
theorem source0_dual_block_proximal_gradient_stepsize_parameter_lower_bound
    (p : ℕ+) (σ : PosReal) :
    dual_based_proximal_gradient_dual_lipschitz_constant
        (source0_dual_block_duplication E p) σ ≤
      ((dual_block_proximal_gradient_stepsize p σ : PosReal) : ℝ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- Local instance justification (proof-local temporary data): this branch uses the
    -- subsingleton hypothesis `hE` only to identify the duplication operator with `0`.
    letI := hE
    have hstepsize_nonneg : 0 ≤ ((dual_block_proximal_gradient_stepsize p σ : PosReal) : ℝ) := by
      rw [dual_block_proximal_gradient_stepsize_coe]
      exact div_nonneg (by exact_mod_cast Nat.zero_le p) (le_of_lt σ.2)
    have hdup : source0_dual_block_duplication E p = 0 := by
      ext z i
      exact Subsingleton.elim _ _
    simpa [dual_based_proximal_gradient_dual_lipschitz_constant_eq, hdup] using hstepsize_nonneg
  · -- Local instance justification (proof-local temporary data): this branch specializes
    -- `dual_block_duplication_fdpg_lipschitz_constant_eq` under the branch hypothesis
    -- `hE : Nontrivial E`.
    letI := hE
    rw [source0_dual_block_duplication_fdpg_lipschitz_constant_eq]
    have hcoe : ((dual_block_proximal_gradient_stepsize p σ : PosReal) : ℝ) = (p : ℝ) / (σ : ℝ) :=
      dual_block_proximal_gradient_stepsize_coe σ
    exact le_of_eq hcoe.symm

/- The canonical Chapter 12.1 constant parameter for Algorithm 12.13 is the block stepsize
`p / σ` specialized to the diagonal duplication operator. -/
abbrev source0_dual_block_proximal_gradient_stepsize_parameter
    (p : ℕ+) (σ : PosReal) :
    DualBasedProximalGradientDualStepsizeParameter (source0_dual_block_duplication E p) σ :=
  ⟨dual_block_proximal_gradient_stepsize p σ,
    source0_dual_block_proximal_gradient_stepsize_parameter_lower_bound E p σ⟩

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- The source-facing trajectory data for Algorithm 12.13: for a strictly positive block count
`p : ℕ+`, the sequences
`(u^k, y^k, w^k, t_k)` follow the fast dual block
proximal-gradient method when `y⁰ = w⁰ = y0`, `t₀ = 1`, each `u^k` realizes the step-(a) argmax,
each block `y_i^(k+1)` satisfies the canonical Chapter 12 one-block step-(b) proximal condition,
the scalar sequence satisfies `t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`, and the extrapolated blocks
satisfy the textbook momentum recursion, recorded in the equivalent public form `w¹ = y¹` and
`w^(k+2) = y^(k+2) + ((t_(k+1) - 1) / t_(k+2)) (y^(k+2) - y^(k+1))`. -/
variable {p : ℕ+}
variable {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
variable {y0 : Fin p → E} {u : ℕ → E} {y w : ℕ → Fin p → E} {t : ℕ → ℝ}

-- The companion statements below inherit the same strictly positive block count `p : ℕ+`.

/- The acceleration field of a fast dual block proximal-gradient primal trajectory expands to the
textbook scalar formula
`t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`. -/
end

section

variable {E : Type u}
variable [NormedAddCommGroup E]

/- Helper for Algorithm 12.13: coordinatewise proximal memberships assemble into proximal
membership for the separable block sum on the `PiLp` product space. -/
end

section

variable {E : Type u}

/- Helper for Algorithm 12.13: scaling the separable block sum by a positive scalar is the same
as scaling each block function. -/
end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : ℕ+}
variable {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
variable {y0 : Fin p → E} {u : ℕ → E} {y w : ℕ → Fin p → E} {t : ℕ → ℝ}

/- Helper for Algorithm 12.13: coordinatewise block step-(b) updates assemble into the global
Chapter 12.4 primal `y`-step for the duplication operator. -/
theorem source0_mem_dual_primal_y_step_of_coordinatewise_block_steps
    {x : E} {v yNext : Fin p → E}
    (hyNext : ∀ i,
      yNext i ∈
        dual_proximal_gradient_primal_y_step
          (g i)
          LinearMap.id
          x
          (v i)
          (dual_block_proximal_gradient_stepsize p σ)) :
    WithLp.toLp 2 yNext ∈
      dual_proximal_gradient_primal_y_step
        (PiLp.separableSum g)
        (source0_dual_block_duplication E p).toLinearMap
        x
        (WithLp.toLp 2 v)
        (dual_block_proximal_gradient_stepsize p σ) := by
  classical
  let L := dual_block_proximal_gradient_stepsize p σ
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
        (fun i ↦ by simpa [L, LinearMap.id_apply] using hq_mem i)
    have hdup :
        (source0_dual_block_duplication E p).toLinearMap x = WithLp.toLp 2 (fun _ : Fin p ↦ x) := by
      ext i
      simp
    -- Rewrite the packaged witness into the Chapter 12.4 global step normal form.
    rw [hdup, smul_separableSum_eq_separableSum_smul]
    simpa [L, WithLp.toLp_sub, WithLp.toLp_smul] using! hq_mem_global
  · -- Transport the coordinate affine update equalities through `WithLp.toLp 2`.
    ext i
    simpa [L, source0_dual_block_duplication_apply] using hq_eq i

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {p : ℕ+}
variable {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
variable {y0 : Fin p → E} {u : ℕ → E} {y w : ℕ → Fin p → E} {t : ℕ → ℝ}

/- Algorithm 12.13: any such trajectory canonically yields the Chapter 12.4 accelerated dual
proximal-gradient primal trajectory for the finite-sum block Hilbert-product model, with
nonsmooth term `PiLp.separableSum g`, duplication operator `dual_block_duplication E p`, and
constant parameter `p / σ`. -/
theorem IsFastDualBlockProximalGradientPrimalTrajectory.source0_toFastDualProximalGradientPrimalTrajectory
    (h : IsFastDualBlockProximalGradientPrimalTrajectory f g σ y0 u y w t) :
    IsFastDualProximalGradientPrimalTrajectory
      f (PiLp.separableSum g) (source0_dual_block_duplication E p).toLinearMap σ
      (source0_dual_block_proximal_gradient_stepsize_parameter E p σ)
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
    exact (source0_mem_dual_primal_x_argmax_duplication_iff).2 (h.primal_step k)
  · intro k
    -- Assemble the coordinatewise block updates into the global duplicated-model proximal step.
    simpa using
      source0_mem_dual_primal_y_step_of_coordinatewise_block_steps
        (g := g) (σ := σ) (x := u k) (v := w k) (yNext := y (k + 1))
        (fun i ↦ h.dual_step k i)
  · -- Recover Algorithm 12.4's source momentum clause from the corrected shifted formulation.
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

/- An Algorithm 12.13 trajectory induces the canonical Algorithm 12.4 accelerated trajectory on
the duplicated block-product model. -/
instance source0_instIsFastDualProximalGradientPrimalTrajectory
    [h : IsFastDualBlockProximalGradientPrimalTrajectory f g σ y0 u y w t] :
    IsFastDualProximalGradientPrimalTrajectory
      f (PiLp.separableSum g) (source0_dual_block_duplication E p).toLinearMap σ
      (source0_dual_block_proximal_gradient_stepsize_parameter E p σ)
      (WithLp.toLp 2 y0)
      u
      (fun k ↦ WithLp.toLp 2 (y k))
      (fun k ↦ WithLp.toLp 2 (w k))
      t :=
  h.toFastDualProximalGradientPrimalTrajectory

end IsFastDualBlockProximalGradientPrimalTrajectory

end
