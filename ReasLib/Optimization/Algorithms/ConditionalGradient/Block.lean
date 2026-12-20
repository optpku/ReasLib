/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SeparableSum
public import ReasLib.Order.Minimizer

/-!
# Randomized block conditional-gradient trajectories

For each realized sequence of blocks, the trajectory starts in the effective
domain of the separable penalty. Each step minimizes the block gradient's
linear form plus the corresponding block penalty, then moves only the sampled
coordinate toward that minimizer by a fraction in `[0, 1]`.

A generated process satisfies these laws on every sample path and uses a single
deterministic minimizer rule depending on the current iterate and sampled block.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

noncomputable section

universe v

section

variable {ι : Type v} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, InnerProductSpace ℝ (Ei i)]

/-- A realized randomized generalized block conditional-gradient trajectory starts in the
effective domain of the separable penalty, selects a minimizer of the sampled block's linearized
objective at every iteration, and updates only that block with a stepsize in `[0, 1]`. -/
def is_randomized_generalized_block_conditional_gradient_trajectory
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : ℕ → PiLp 2 Ei) (sampled_block : ℕ → ι)
    (point : (k : ℕ) → Ei (sampled_block k))
    (t : ℕ → Set.Icc (0 : ℝ) 1) : Prop :=
  x 0 ∈ effective_domain (PiLp.separableSum g) ∧
    (∀ k, point k ∈ unconstrained_problem_solutions
      (fun v => ((inner ℝ v (block_gradient (sampled_block k) (x k)) : ℝ) : EReal) +
        g (sampled_block k) v)) ∧
    (∀ k, x (k + 1) =
      x k + @PiLp.single (2 : ENNReal) _ _ (Classical.decEq _) _ (sampled_block k)
        ((t k : ℝ) • (point k - x k (sampled_block k))))

/-- A randomized generalized block conditional-gradient trajectory starts in the effective
domain of the separable penalty. -/
theorem is_randomized_generalized_block_conditional_gradient_trajectory_zero
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → PiLp 2 Ei} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t) :
    x 0 ∈ effective_domain (PiLp.separableSum g) :=
  h.1

/-- At every iteration of a randomized generalized block conditional-gradient trajectory, the
selected point globally minimizes the sampled block's linearized objective. -/
theorem is_randomized_generalized_block_conditional_gradient_trajectory_argmin
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → PiLp 2 Ei} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t)
    (k : ℕ) :
    point k ∈ unconstrained_problem_solutions
      (fun v => ((inner ℝ v (block_gradient (sampled_block k) (x k)) : ℝ) : EReal) +
        g (sampled_block k) v) :=
  h.2.1 k

/-- Each successor iterate of a randomized generalized block conditional-gradient trajectory
adds the stepsize-scaled displacement toward the selected point in the sampled block. -/
theorem is_randomized_generalized_block_conditional_gradient_trajectory_step
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → PiLp 2 Ei} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t)
    (k : ℕ) :
    x (k + 1) =
      x k + @PiLp.single (2 : ENNReal) _ _ (Classical.decEq _) _ (sampled_block k)
        ((t k : ℝ) • (point k - x k (sampled_block k))) :=
  h.2.2 k

/-- A randomized block conditional-gradient process satisfies the realized trajectory laws on
every sample path, and a deterministic block point rule selects its minimizers from the current
iterate and sampled block. -/
structure IsGeneratedByRandomizedBlockConditionalGradient
    {Ξ : Type*}
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : ℕ → Ξ → PiLp 2 Ei)
    (sampled_block : ℕ → Ξ → ι)
    (point : (k : ℕ) → (ω : Ξ) → Ei (sampled_block k ω))
    (t : ℕ → Set.Icc (0 : ℝ) 1) : Prop where
  /-- Every sample path is a realized block conditional-gradient trajectory. -/
  trajectory :
    ∀ ω, is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient (fun n ↦ x n ω) (fun n ↦ sampled_block n ω) (fun n ↦ point n ω) t
  /-- A deterministic block point rule selects the realized minimizer. -/
  point_rule :
    ∃ pointRule : (i : ι) → PiLp 2 Ei → Ei i,
      ∀ n ω, point n ω = pointRule (sampled_block n ω) (x n ω)

/-- Construct a generated process from the trajectory law on each sample path and a deterministic
rule for selecting the sampled block's minimizer. -/
def IsGeneratedByRandomizedBlockConditionalGradient.of_clauses
    {Ξ : Type*}
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → Ξ → PiLp 2 Ei} {sampled_block : ℕ → Ξ → ι}
    {point : (k : ℕ) → (ω : Ξ) → Ei (sampled_block k ω)}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (trajectory : ∀ ω, is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient (fun n ↦ x n ω) (fun n ↦ sampled_block n ω) (fun n ↦ point n ω) t)
    (point_rule : ∃ pointRule : (i : ι) → PiLp 2 Ei → Ei i,
      ∀ n ω, point n ω = pointRule (sampled_block n ω) (x n ω)) :
    IsGeneratedByRandomizedBlockConditionalGradient g block_gradient x sampled_block point t :=
  ⟨trajectory, point_rule⟩

end
