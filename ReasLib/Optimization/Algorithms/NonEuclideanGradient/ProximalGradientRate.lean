/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.StepsizeRule
import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.Analysis.Convex.FunctionScaling
import ReasLib.Optimization.Problems.MirrorC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Objective rate for non-Euclidean proximal gradient

For convex composite minimization with a differentiable unit Bregman
potential, the constant-curvature and backtracking rules give a
nonincreasing objective sequence. A three-point inequality controls each
normalized successor gap by the drop in Bregman distance from an optimizer.
Telescoping those drops and using monotonicity bounds the gap at positive
index `k` by `α L_f / k` times the initial Bregman distance.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient
open NonEuclideanGradientMethod

namespace NonEuclideanProximalGradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f g ω : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
variable {x : ℕ → E} {L : ℕ → PosReal} {α : ℝ} {xStar : E}

omit [FiniteDimensional ℝ E] in
/-- A real scalar multiple of a continuous linear functional is convex after lifting to
the extended reals. -/
private lemma finiteLinearTerm_isConvexFunction
    (ell : E →L[ℝ] ℝ) (c : ℝ) :
    is_convex_function (fun u ↦ (((c * ell u : ℝ)) : EReal)) := by
  have hlinear_convex : ConvexOn ℝ Set.univ (fun u ↦ c * ell u) :=
    (c • ell).toLinearMap.convexOn convex_univ
  exact Function.toEReal_isConvexFunction hlinear_convex

/-- The scaled linearized penalty at iteration `n` is the sum of the derivative of the
real part of `f` at `x n`, applied to the comparator, and the penalty `g`, both divided
by the positive curvature `L n`. -/
abbrev scaledLinearizedObjective
    (f g : E → EReal) (x : ℕ → E) (L : ℕ → PosReal) (n : ℕ) : E → EReal :=
  mirrorCLinearPenalty g (fderiv ℝ (fun y ↦ (f y).toReal) (x n)) ((L n : ℝ)⁻¹)

omit hproblem in
/-- Positive reciprocal-curvature scaling and addition of the finite linearization preserve
the effective domain of the penalty `g`. -/
theorem scaledLinearizedObjective_effectiveDomain
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (n : ℕ) :
    effective_domain (scaledLinearizedObjective f g x L n) =
      effective_domain g := by
  exact mirrorCLinearPenalty_effectiveDomain_eq g _
    (inv_pos.mpr (PosReal.coe_pos (L n)))

omit hproblem in
/-- For a convex composite smooth problem, the scaled linearized penalty is proper and convex. -/
theorem scaledLinearizedObjective_proper_convex
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (n : ℕ) :
    IsProperExtendedRealFunction (scaledLinearizedObjective f g x L n) ∧
      is_convex_function (scaledLinearizedObjective f g x L n) := by
  let μ : PosReal := ⟨(L n : ℝ)⁻¹, inv_pos.mpr (PosReal.coe_pos (L n))⟩
  let scaledG : E → EReal := (μ : EReal) • g
  have hscaled_proper : IsProperExtendedRealFunction scaledG :=
    scaled_function_proper_of_pos g μ hproblem.g_proper
  have hscaled_convex : is_convex_function scaledG :=
    scaled_function_convex_of_pos g μ hproblem.g_proper hproblem.g_convex
  constructor
  · exact MirrorC.isProper_add_toEReal_linear
      ((L n : ℝ)⁻¹ • fderiv ℝ (fun y ↦ (f y).toReal) (x n)) hscaled_proper
  · have hlinear_convex := finiteLinearTerm_isConvexFunction
      (fderiv ℝ (fun y ↦ (f y).toReal) (x n)) ((L n : ℝ)⁻¹)
    have hsum_convex := is_convex_function_pointwise_add hlinear_convex hscaled_convex
      (fun _ ↦ EReal.coe_ne_bot _) hscaled_proper.ne_bot
    exact hsum_convex

/-- At a differentiable base point of the finite restriction of a convex extended-real function,
the gradient gives an affine lower support throughout the effective domain. -/
private lemma toReal_support_at_basepoint
    (hf_convex : is_convex_function f)
    (hf_ne_bot : ∀ z, f z ≠ ⊥)
    {xBase y : E}
    (hxBase : xBase ∈ effective_domain f)
    (hxDiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) xBase)
    (hy : y ∈ effective_domain f) :
    (f y).toReal ≥ (f xBase).toReal +
      inner ℝ (∇ (fun z ↦ (f z).toReal) xBase) (y - xBase) := by
  have hconv := convexOn_toReal_of_is_convex_function hf_convex (fun z _ ↦ hf_ne_bot z)
  have hs := hconv.firstOrder_of_hasFDerivAt hxDiff.hasFDerivAt hxBase hy
  rwa [hxDiff.hasGradientAt.fderiv_apply] at hs

/-- With a differentiable unit Bregman potential and the constant-or-B5 stepsize schedule,
the successor objective is bounded by the Bregman-regularized local model at every comparator. -/
theorem successor_le_textbook_model
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : hproblem.ConstantOrBacktrackingB5StepsizeRule hω x L)
    (n : ℕ) (u : E) :
    (f + g) (x (n + 1)) ≤ non_euclidean_textbook_model f g ω (x n) (L n) u := by
  have hxng := (is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj n).1
  have hxn1g :=
    (is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj (n + 1)).1
  have hxns :=
    (is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj n).2
  have hupper := hproblem.upper_model_of_constantOrBacktrackingB5Rule hω htraj hrule n
  have hquad :
      (((((L n : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
        ((((L n : ℝ) * B[ω] (x (n + 1)) (x n) : ℝ)) : EReal) := by
    have hbreg :
        ((1 : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ (2 : ℕ) ≤
          B[ω] (x (n + 1)) (x n) := by
      simpa using
        bregmanDistance_lower_quadratic_bound_of_strongConvexOn
          hω.strongConvexOn hxn1g hxng (hω_diff (x n) hxns)
    have hLn_nonneg : 0 ≤ (L n : ℝ) := le_of_lt (PosReal.coe_pos (L n))
    have hscaled :
        (L n : ℝ) * (((1 : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ (2 : ℕ)) ≤
          (L n : ℝ) * B[ω] (x (n + 1)) (x n) :=
      mul_le_mul_of_nonneg_left hbreg hLn_nonneg
    have hscaled' :
        (((L n : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ (2 : ℕ)) ≤
          (L n : ℝ) * B[ω] (x (n + 1)) (x n) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled
    exact_mod_cast hscaled'
  have hmodel_min :=
    non_euclidean_proximal_gradient_step.isMinOn_textbook_model_univ hω
      (is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj n)
      (is_non_euclidean_proximal_gradient_trajectory_mem_step htraj n)
  have hmodel_succ :
      (f + g) (x (n + 1)) ≤
        non_euclidean_textbook_model f g ω (x n) (L n) (x (n + 1)) := by
    calc
      (f + g) (x (n + 1))
          = f (x (n + 1)) + g (x (n + 1)) := by
              rfl
      _ ≤
          (f (x n) +
              ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x n)) (x (n + 1) - x n) +
                ((L n : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ (2 : ℕ) : ℝ) : EReal)) +
            g (x (n + 1)) := by
              simpa [add_assoc, add_left_comm, add_comm] using
                add_le_add_right hupper (g (x (n + 1)))
      _ ≤
          (f (x n) +
              ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x n)) (x (n + 1) - x n) : ℝ) : EReal)) +
            g (x (n + 1)) +
            ((((L n : ℝ) * B[ω] (x (n + 1)) (x n) : ℝ)) : EReal) := by
              simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using
                add_le_add_left hquad
                  ((f (x n) +
                    ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x n)) (x (n + 1) - x n) : ℝ) :
                      EReal)) +
                    g (x (n + 1)))
      _ = non_euclidean_textbook_model f g ω (x n) (L n) (x (n + 1)) := by
            simp [non_euclidean_textbook_model, add_assoc, add_left_comm, add_comm]
  calc
    (f + g) (x (n + 1)) ≤ non_euclidean_textbook_model f g ω (x n) (L n) (x (n + 1)) := hmodel_succ
    _ ≤ non_euclidean_textbook_model f g ω (x n) (L n) u :=
      (isMinOn_univ_iff.mp hmodel_min) u

/-- For a convex composite smooth problem with a unit Bregman potential differentiable on
its subdifferential domain, the constant-or-B5 schedule makes the composite objective
nonincreasing along the non-Euclidean proximal-gradient trajectory. -/
theorem objective_values_antitone
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : hproblem.ConstantOrBacktrackingB5StepsizeRule hω x L) :
    Antitone (fun k ↦ (f + g) (x k)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  simpa [non_euclidean_textbook_model, Pi.add_apply] using
    successor_le_textbook_model hω hω_diff htraj hrule n (x n)

omit hproblem in
/-- At each comparator in the effective domain of `g`, convexity of `f` bounds the Bregman-regularized
local model by the composite objective plus the same Bregman penalty. -/
theorem textbook_model_le_objective_add_bregman
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    {n : ℕ} {u : E} (hu : u ∈ effective_domain g) :
    non_euclidean_textbook_model f g ω (x n) (L n) u ≤
      (f + g) u + ((((L n : ℝ) * B[ω] u (x n) : ℝ) : EReal)) := by
  have hdiff := is_non_euclidean_proximal_gradient_trajectory_differentiable_at htraj n
  have hxBase_finite : x n ∈ finite_domain f := interior_subset hdiff.1
  have hxBase_eff : x n ∈ effective_domain f := by
    exact hxBase_finite.1
  have hxBase_val :
      f (x n) = (((f (x n)).toReal : ℝ) : EReal) := by
    exact differentiable_at_value_eq_coe_toReal hdiff
  have hu_eff : u ∈ effective_domain f := by
    exact interior_subset
      (hproblem.g_effective_domain_subset_interior_f_effective_domain hu)
  have hu_val :
      f u = (((f u).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne
        (hproblem.f_ne_bot u)).symm
  have hsupport :
      (f (x n)).toReal +
          inner ℝ (∇ (fun z ↦ (f z).toReal) (x n)) (u - x n) ≤
        (f u).toReal := by
    exact toReal_support_at_basepoint
      hproblem.f_convex
      hproblem.f_ne_bot
      hxBase_eff hdiff.2 hu_eff
  have hlinearized_le :
      f (x n) + ((inner ℝ (∇ (fun z ↦ (f z).toReal) (x n)) (u - x n) : ℝ) : EReal) ≤
        f u := by
    rw [hxBase_val, hu_val]
    simpa [EReal.coe_add] using (EReal.coe_le_coe hsupport)
  calc
    non_euclidean_textbook_model f g ω (x n) (L n) u
        =
          (f (x n) +
              ((inner ℝ (∇ (fun z ↦ (f z).toReal) (x n)) (u - x n) : ℝ) : EReal)) +
            (g u + ((((L n : ℝ) * B[ω] u (x n) : ℝ) : EReal))) := by
              simp [non_euclidean_textbook_model, add_assoc]
    _ ≤
          f u + (g u + ((((L n : ℝ) * B[ω] u (x n) : ℝ) : EReal))) := by
              exact add_le_add_left hlinearized_le _
    _ = (f + g) u + ((((L n : ℝ) * B[ω] u (x n) : ℝ) : EReal)) := by
          simp [Pi.add_apply, add_assoc]

/-- The optimal value of a convex composite smooth problem bounds each indexed objective value
from below. -/
private lemma optimalValue_le_objective
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (n : ℕ) :
    (FOpt : EReal) ≤ (f + g) (x n) := by
  exact hproblem.optimal_value_isGLB.1 ⟨x n, rfl⟩

/-- Each successor of a non-Euclidean proximal-gradient trajectory globally minimizes the
second-prox objective formed from the scaled linearized penalty and the present base point. -/
theorem successor_minimizes_secondProx
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (n : ℕ) :
    IsMinOn
      (secondProxObjective (scaledLinearizedObjective f g x L n) ω (x n))
      Set.univ (x (n + 1)) := by
  have hdiff := is_non_euclidean_proximal_gradient_trajectory_differentiable_at htraj n
  have hstep := is_non_euclidean_proximal_gradient_trajectory_mem_step htraj n
  have hscaled_step :
      x (n + 1) ∈ effective_domain g ∧
        IsMinOn (scaled_bregman_objective f g ω (x n) (L n)) Set.univ (x (n + 1)) := by
    exact
      (non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ
        hω hdiff (is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj n)).1 hstep
  exact hscaled_step.2

/-- At a second-prox minimizer where the potential is differentiable, the gradient difference
paired with the displacement to a feasible comparator is bounded by the extended-real penalty difference. -/
private lemma secondProx_optimality_ereal
    {psi omega : E → EReal} (hpsi_proper : IsProperExtendedRealFunction psi)
    (hpsi_convex : is_convex_function psi)
    {a b : E} (ha_eff : a ∈ effective_domain psi)
    (ha_sub : a ∈ subdifferential_domain omega)
    (homega_diff : ∀ z ∈ subdifferential_domain omega,
      DifferentiableAt ℝ (fun w ↦ (omega w).toReal) z)
    (ha : IsMinOn (fun z ↦ psi z + B[omega] z b) Set.univ a) :
    ∀ u ∈ effective_domain psi,
      (inner ℝ
          ((∇ (fun z ↦ (omega z).toReal) b) - (∇ (fun z ↦ (omega z).toReal) a))
          (u - a) : EReal) ≤
        psi u - psi a := by
  intro u hu
  have hreal := secondProxOptimality_real_of_differentiableAt
    hpsi_proper hpsi_convex (show IsMinOn (secondProxObjective psi omega b) Set.univ a from ha)
    ha_eff hu (homega_diff a ha_sub)
  have hcast := EReal.coe_le_coe hreal
  rwa [EReal.coe_sub,
    EReal.coe_toReal (mem_effective_domain.mp hu).ne (hpsi_proper.ne_bot u),
    EReal.coe_toReal (mem_effective_domain.mp ha_eff).ne (hpsi_proper.ne_bot a)] at hcast

omit hproblem in
/-- The scaled penalty at the successor plus the two Bregman distances through the successor
is bounded by the comparator penalty plus its Bregman distance to the base point. -/
private lemma scaledLinearizedObjective_three_point
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (n : ℕ) {u : E} (hu : u ∈ effective_domain g) :
    scaledLinearizedObjective f g x L n (x (n + 1)) +
      (((B[ω] u (x (n + 1)) + B[ω] (x (n + 1)) (x n) : ℝ)) : EReal) ≤
    scaledLinearizedObjective f g x L n u +
      (((B[ω] u (x n) : ℝ)) : EReal) := by
  let ψ : E → EReal := scaledLinearizedObjective f g x L n
  rcases scaledLinearizedObjective_proper_convex
      hproblem n with
    ⟨hψ_proper, hψ_convex⟩
  have huψ : u ∈ effective_domain ψ := by
    simpa [ψ, scaledLinearizedObjective_effectiveDomain hproblem n] using hu
  have hmin :
      IsMinOn (secondProxObjective ψ ω (x n)) Set.univ (x (n + 1)) := by
    simpa [ψ] using
      successor_minimizes_secondProx hω htraj n
  have hsucc_eff :
      x (n + 1) ∈ effective_domain ψ := by
    exact SecondProxObjective.minimizer_mem_effective_domain hψ_proper hmin
  have hmin_apply :
      IsMinOn (fun z ↦ ψ z + B[ω] z (x n)) Set.univ (x (n + 1)) := by
    exact hmin
  have hopt :
      (inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
          (u - x (n + 1)) : ℝ) ≤
        ψ u - ψ (x (n + 1)) := by
    simpa [ψ] using
      secondProx_optimality_ereal
        hψ_proper hψ_convex hsucc_eff
        (is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj (n + 1)).2
        hω_diff hmin_apply u huψ
  have hopt_add :
      (((inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
          (u - x (n + 1)) : ℝ)) : EReal) +
        ψ (x (n + 1)) ≤
      ψ u := by
    exact
      (EReal.le_sub_iff_add_le
        (.inl (hψ_proper.ne_bot (x (n + 1))))
        (.inl (mem_effective_domain.mp hsucc_eff).ne)).1 hopt
  have hthree :
      ((((inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
          (u - x (n + 1)) +
          B[ω] u (x n) : ℝ)) : EReal)) =
        (((B[ω] u (x (n + 1)) + B[ω] (x (n + 1)) (x n) : ℝ)) : EReal) := by
    exact congrArg (fun r : ℝ ↦ (r : EReal))
        (bregmanDistance_three_point_add ω u (x (n + 1)) (x n))
  have hshift :
      (((inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
          (u - x (n + 1)) : ℝ)) : EReal) +
        ψ (x (n + 1)) +
        (((B[ω] u (x n) : ℝ)) : EReal) ≤
      ψ u + (((B[ω] u (x n) : ℝ)) : EReal) := by
    simpa [add_assoc, add_left_comm, add_comm] using
      add_le_add_right hopt_add ((((B[ω] u (x n) : ℝ)) : EReal))
  calc
    ψ (x (n + 1)) +
        (((B[ω] u (x (n + 1)) + B[ω] (x (n + 1)) (x n) : ℝ)) : EReal)
        = ψ (x (n + 1)) +
            ((((inner ℝ
                ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
                (u - x (n + 1)) +
                B[ω] u (x n) : ℝ)) : EReal)) := by
              rw [hthree]
    _ = (((inner ℝ
            ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
            (u - x (n + 1)) : ℝ)) : EReal) +
          ψ (x (n + 1)) +
          (((B[ω] u (x n) : ℝ)) : EReal) := by
            simp [EReal.coe_add, add_left_comm, add_comm]
    _ ≤ ψ u + (((B[ω] u (x n) : ℝ)) : EReal) := hshift

omit hproblem in
/-- The scaled Bregman objective at the successor plus the comparator-to-successor Bregman
distance is bounded by the scaled Bregman objective at any feasible comparator. -/
theorem scaled_objective_three_point
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (n : ℕ) {u : E} (hu : u ∈ effective_domain g) :
    scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
      (((B[ω] u (x (n + 1)) : ℝ)) : EReal) ≤
    scaled_bregman_objective f g ω (x n) (L n) u := by
  simpa only [scaled_bregman_objective_apply, scaledLinearizedObjective, mirrorCLinearPenalty_apply,
    ← EReal.coe_inv, EReal.coe_add, add_assoc, add_left_comm, add_comm] using
    scaledLinearizedObjective_three_point hproblem hω hω_diff htraj n hu

/-- On the effective domain of the penalty, the composite objective equals the coercion of its real value. -/
private lemma objective_eq_coe_toReal
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    {z : E} (hz : z ∈ effective_domain g) :
    (f + g) z = (((((f + g) z).toReal : ℝ)) : EReal) := by
  rw [IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
    (hproblem := hproblem) hz, EReal.toReal_coe]

omit [FiniteDimensional ℝ E] in
/-- Every positive-index iterate of a non-Euclidean proximal-gradient trajectory belongs to
the effective domain of the penalty. -/
private lemma positive_iterate_mem_effective_domain
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    {n : ℕ} (_hn : 1 ≤ n) :
    x n ∈ effective_domain g := by
  exact (is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj n).1

/-- The coercion of the real objective gap at a positive-index iterate equals the extended-real gap. -/
private lemma positive_iterate_gap_coe
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    {n : ℕ} (hn : 1 ≤ n) :
    (((((f + g) (x n)).toReal - FOpt : ℝ)) : EReal) = (f + g) (x n) - (FOpt : EReal) := by
  exact objectiveMinusFOpt_eq_coe_sub_toReal_of_memEffectiveDomainG (hproblem := hproblem)
    (positive_iterate_mem_effective_domain htraj hn)

/-- The real objective gap at a positive-index iterate is nonnegative. -/
private lemma positive_iterate_gap_nonneg
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ((f + g) (x n)).toReal - FOpt := by
  exact sub_nonneg.mpr (toReal_ge_FOpt_of_memEffectiveDomainG (hproblem := hproblem)
    (positive_iterate_mem_effective_domain htraj hn))

/-- The successor objective plus the curvature-scaled Bregman distance from an optimizer to
the successor is bounded by the optimizer objective plus the corresponding distance to the base point. -/
private lemma successor_objective_add_bregman_le_optimizer
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : hproblem.NonEuclideanSublinearRateStepsizeRule hω x L α)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    (f + g) (x (n + 1)) + ((((L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal) ≤
      (f + g) xStar + ((((L n : ℝ) * B[ω] xStar (x n) : ℝ)) : EReal) := by
  let c : EReal :=
    (((f (x n)).toReal - inner ℝ (∇ (fun y ↦ (f y).toReal) (x n)) (x n) : ℝ) : EReal)
  have hdiff := is_non_euclidean_proximal_gradient_trajectory_differentiable_at htraj n
  have hxStar_eff :
      xStar ∈ effective_domain g :=
    IsConvexCompositeSmoothMinimizationProblem.mem_effective_domain_g_of_mem_optimalSet hproblem hxStar
  have hrule_cb5 :
      hproblem.ConstantOrBacktrackingB5StepsizeRule hω x L :=
    hproblem.sublinearRateStepsizeRule_constantOrBacktrackingB5 hrule
  have hsucc_le_model :
      (f + g) (x (n + 1)) ≤ non_euclidean_textbook_model f g ω (x n) (L n) (x (n + 1)) :=
    successor_le_textbook_model
      hω hω_diff htraj hrule_cb5 n (x (n + 1))
  have hcompare_model :
      non_euclidean_textbook_model f g ω (x n) (L n) (x (n + 1)) +
          ((((L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal) ≤
        non_euclidean_textbook_model f g ω (x n) (L n) xStar := by
    have hLn_nonneg : (0 : EReal) ≤ ((L n : ℝ) : EReal) := by
      exact_mod_cast le_of_lt (PosReal.coe_pos (L n))
    have hscaled :
        ((L n : ℝ) : EReal) *
            (scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
              (((B[ω] xStar (x (n + 1)) : ℝ)) : EReal)) ≤
          ((L n : ℝ) : EReal) * scaled_bregman_objective f g ω (x n) (L n) xStar := by
      exact mul_le_mul_of_nonneg_left
        (scaled_objective_three_point
          hproblem hω hω_diff htraj n hxStar_eff)
        hLn_nonneg
    have hshift :
        c +
            ((L n : ℝ) : EReal) *
              (scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
                (((B[ω] xStar (x (n + 1)) : ℝ)) : EReal)) ≤
          c + ((L n : ℝ) : EReal) * scaled_bregman_objective f g ω (x n) (L n) xStar := by
      simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hscaled c
    have hlhs :
        non_euclidean_textbook_model f g ω (x n) (L n) (x (n + 1)) +
            ((((L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal) =
          c +
            ((L n : ℝ) : EReal) *
              (scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
                (((B[ω] xStar (x (n + 1)) : ℝ)) : EReal)) := by
      have hdistrib :
          ((L n : ℝ) : EReal) *
              scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
            ((L n : ℝ) : EReal) * (((B[ω] xStar (x (n + 1)) : ℝ)) : EReal) =
          ((L n : ℝ) : EReal) *
            (scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
              (((B[ω] xStar (x (n + 1)) : ℝ)) : EReal)) := by
        rw [← EReal.left_distrib_of_nonneg_of_ne_top
          hLn_nonneg (EReal.coe_ne_top _)]
      calc
        non_euclidean_textbook_model f g ω (x n) (L n) (x (n + 1)) +
            ((((L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal)
            =
          c +
              ((L n : ℝ) : EReal) * scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
                ((((L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal) := by
                  rw [non_euclidean_model_eq_constant_add_scaled_bregman_objective
                    f g ω (x n) (x (n + 1)) (L n) hdiff]
        _ = c +
                ((L n : ℝ) : EReal) * scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
                  ((L n : ℝ) : EReal) * (((B[ω] xStar (x (n + 1)) : ℝ)) : EReal) := by
                rw [EReal.coe_mul]
        _ = c +
                ((L n : ℝ) : EReal) *
                  (scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
                    (((B[ω] xStar (x (n + 1)) : ℝ)) : EReal)) := by
                exact (add_assoc _ _ _).trans
                  (congrArg (fun t : EReal ↦ c + t) hdistrib)
    have hrhs :
        c + ((L n : ℝ) : EReal) * scaled_bregman_objective f g ω (x n) (L n) xStar =
          non_euclidean_textbook_model f g ω (x n) (L n) xStar := by
      rw [non_euclidean_model_eq_constant_add_scaled_bregman_objective
        f g ω (x n) xStar (L n) hdiff]
    calc
      non_euclidean_textbook_model f g ω (x n) (L n) (x (n + 1)) +
          ((((L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal)
          = c +
              ((L n : ℝ) : EReal) *
                (scaled_bregman_objective f g ω (x n) (L n) (x (n + 1)) +
                  (((B[ω] xStar (x (n + 1)) : ℝ)) : EReal)) := hlhs
      _ ≤ c + ((L n : ℝ) : EReal) * scaled_bregman_objective f g ω (x n) (L n) xStar := hshift
      _ = non_euclidean_textbook_model f g ω (x n) (L n) xStar := hrhs
  have hmodel_le_objective :
      non_euclidean_textbook_model f g ω (x n) (L n) xStar ≤
        (f + g) xStar + ((((L n : ℝ) * B[ω] xStar (x n) : ℝ)) : EReal) :=
    textbook_model_le_objective_add_bregman
      hproblem htraj hxStar_eff
  calc
    (f + g) (x (n + 1)) + ((((L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal)
        ≤ non_euclidean_textbook_model f g ω (x n) (L n) (x (n + 1)) +
            ((((L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal) := by
              simpa [add_comm] using
                add_le_add_right hsucc_le_model
                  ((((L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal)
    _ ≤ non_euclidean_textbook_model f g ω (x n) (L n) xStar := hcompare_model
    _ ≤ (f + g) xStar + ((((L n : ℝ) * B[ω] xStar (x n) : ℝ)) : EReal) := hmodel_le_objective

/-- Under the sublinear-rate rule, the real successor objective gap is bounded by the current
curvature times the drop in Bregman distance from any optimizer to the trajectory. -/
theorem one_step_gap_le_bregman_drop
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : hproblem.NonEuclideanSublinearRateStepsizeRule hω x L α)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    ((f + g) (x (n + 1))).toReal - FOpt ≤
      (L n : ℝ) * (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) := by
  have hxsucc_eff :
      x (n + 1) ∈ effective_domain g :=
    positive_iterate_mem_effective_domain
      htraj (Nat.succ_le_succ (Nat.zero_le n))
  have hbridge :=
    successor_objective_add_bregman_le_optimizer
      hω hω_diff htraj hrule hxStar n
  have hsucc_obj :
      (f + g) (x (n + 1)) = (((((f + g) (x (n + 1))).toReal : ℝ)) : EReal) :=
    objective_eq_coe_toReal
      hproblem hxsucc_eff
  have hopt_obj :
      (f + g) xStar = (FOpt : EReal) :=
    IsConvexCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet
      hproblem hxStar
  have hbridge_realE :
      (((((f + g) (x (n + 1))).toReal + (L n : ℝ) * B[ω] xStar (x (n + 1)) : ℝ)) : EReal) ≤
        ((((FOpt + (L n : ℝ) * B[ω] xStar (x n) : ℝ)) : EReal)) := by
    rw [hsucc_obj, hopt_obj] at hbridge
    simpa [EReal.coe_add, EReal.coe_mul, add_assoc, add_left_comm, add_comm] using hbridge
  have hbridge_real :
      ((f + g) (x (n + 1))).toReal + (L n : ℝ) * B[ω] xStar (x (n + 1)) ≤
        FOpt + (L n : ℝ) * B[ω] xStar (x n) :=
    EReal.coe_le_coe_iff.mp hbridge_realE
  linarith

/-- The real successor gap divided by `α * Lf` is bounded by the one-step Bregman distance drop
from an optimizer. -/
private lemma normalized_gap_le_bregman_drop
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : hproblem.NonEuclideanSublinearRateStepsizeRule hω x L α)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    (((f + g) (x (n + 1))).toReal - FOpt) / (α * (Lf : ℝ)) ≤
      B[ω] xStar (x n) - B[ω] xStar (x (n + 1)) := by
  have hstep :=
    one_step_gap_le_bregman_drop
      hω hω_diff htraj hrule hxStar n
  have hgap_nonneg :
      0 ≤ ((f + g) (x (n + 1))).toReal - FOpt :=
    positive_iterate_gap_nonneg
      hproblem htraj (Nat.succ_le_succ (Nat.zero_le n))
  have hdrop_nonneg :
      0 ≤ B[ω] xStar (x n) - B[ω] xStar (x (n + 1)) := by
    have hLn_pos : 0 < (L n : ℝ) := PosReal.coe_pos (L n)
    nlinarith
  have hscale_le :
      (L n : ℝ) * (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) ≤
        (α * (Lf : ℝ)) * (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) := by
    exact
      mul_le_mul_of_nonneg_right
        (SublinearRateRule.stepsize_le
          hω htraj hrule n)
        hdrop_nonneg
  have hαLf_pos : 0 < α * (Lf : ℝ) := by
    exact
      mul_pos
        (SublinearRateRule.alpha_pos
          hω hrule)
        (hproblem.sublinearRateStepsizeRule_lf_pos_of_nonEuclidean hrule)
  have hscaled :
      ((f + g) (x (n + 1))).toReal - FOpt ≤
        (α * (Lf : ℝ)) * (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) := by
    exact le_trans hstep hscale_le
  exact (div_le_iff₀ hαLf_pos).2 <| by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled

/-- The sum of the normalized successor gaps through iteration `K + 1` plus the terminal
Bregman distance from an optimizer is bounded by the initial Bregman distance. -/
theorem sum_normalized_gaps_add_bregman_le
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : hproblem.NonEuclideanSublinearRateStepsizeRule hω x L α)
    (hxStar : xStar ∈ XStar)
    (K : ℕ) :
    Finset.sum (Finset.range (K + 1))
        (fun i ↦ (((f + g) (x (i + 1))).toReal - FOpt) / (α * (Lf : ℝ))) +
      B[ω] xStar (x (K + 1)) ≤
    B[ω] xStar (x 0) := by
  let gap : ℕ → ℝ :=
    fun i ↦ (((f + g) (x (i + 1))).toReal - FOpt) / (α * (Lf : ℝ))
  induction K with
  | zero =>
      have hstep :=
        normalized_gap_le_bregman_drop
          hω hω_diff htraj hrule hxStar 0
      have hbase :
          gap 0 + B[ω] xStar (x (0 + 1)) ≤ B[ω] xStar (x 0) := by
        have hstep' :
            gap 0 ≤ B[ω] xStar (x 0) - B[ω] xStar (x (0 + 1)) := by
          simpa [gap] using hstep
        exact (le_sub_iff_add_le).1 hstep'
      simpa [gap, Finset.sum_range_one] using hbase
  | succ K ih =>
      have hstep :=
        normalized_gap_le_bregman_drop
          hω hω_diff htraj hrule hxStar (K + 1)
      have hstep' :
          gap (K + 1) + B[ω] xStar (x (K + 2)) ≤ B[ω] xStar (x (K + 1)) := by
        have hstep'' :
            gap (K + 1) ≤
              B[ω] xStar (x (K + 1)) - B[ω] xStar (x (K + 2)) := by
          simpa [gap] using hstep
        exact (le_sub_iff_add_le).1 hstep''
      calc
        Finset.sum (Finset.range (K + 2)) gap + B[ω] xStar (x (K + 2))
            =
          Finset.sum (Finset.range (K + 1)) gap +
            (gap (K + 1) + B[ω] xStar (x (K + 2))) := by
              rw [Finset.sum_range_succ]
              ring
        _ ≤
          Finset.sum (Finset.range (K + 1)) gap +
            B[ω] xStar (x (K + 1)) := by
              have hprefix_add :=
                add_le_add_left hstep' (Finset.sum (Finset.range (K + 1)) gap)
              simpa [add_assoc, add_left_comm, add_comm] using hprefix_add
        _ ≤ B[ω] xStar (x 0) := ih

/-- For a convex composite smooth problem with a differentiable unit Bregman potential and the
non-Euclidean sublinear-rate schedule, the objective gap at each positive index `k` is at most
`α * Lf` times the initial Bregman distance from any optimizer, divided by `k`. -/
theorem objective_gap_le
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (htraj : is_non_euclidean_proximal_gradient_trajectory f g ω x L)
    (hrule : hproblem.NonEuclideanSublinearRateStepsizeRule hω x L α)
    (hxStar : xStar ∈ XStar) (k : ℕ) (hk : 1 ≤ k) :
    (f + g) (x k) - (FOpt : EReal) ≤
      (((α * (Lf : ℝ) * B[ω] xStar (x 0) / (k : ℝ) : ℝ)) : EReal) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hk
  let gap : ℕ → ℝ :=
    fun i ↦ (((f + g) (x (i + 1))).toReal - FOpt) / (α * (Lf : ℝ))
  have hprefix :=
    sum_normalized_gaps_add_bregman_le
      hω hω_diff htraj hrule hxStar K
  have hrule_cb5 :
      hproblem.ConstantOrBacktrackingB5StepsizeRule hω x L :=
    hproblem.sublinearRateStepsizeRule_constantOrBacktrackingB5 hrule
  have hanti_obj :=
    objective_values_antitone
      hω hω_diff htraj hrule_cb5
  have hαLf_pos : 0 < α * (Lf : ℝ) := by
    exact
      mul_pos
        (SublinearRateRule.alpha_pos
          hω hrule)
        (hproblem.sublinearRateStepsizeRule_lf_pos_of_nonEuclidean hrule)
  have hxStar_eff :
      xStar ∈ effective_domain g :=
    IsConvexCompositeSmoothMinimizationProblem.mem_effective_domain_g_of_mem_optimalSet hproblem hxStar
  have hsum_lower :
      ((K + 1 : ℝ) * gap K) ≤
        Finset.sum (Finset.range (K + 1)) gap := by
    calc
      ((K + 1 : ℝ) * gap K) =
          Finset.sum (Finset.range (K + 1)) (fun _ ↦ gap K) := by
            simp
      _ ≤ Finset.sum (Finset.range (K + 1)) gap := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have hi_le : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hobj :
                (f + g) (x (K + 1)) ≤ (f + g) (x (i + 1)) :=
              hanti_obj (Nat.succ_le_succ hi_le)
            have hK_eff :
                x (K + 1) ∈ effective_domain g :=
              positive_iterate_mem_effective_domain
                htraj (Nat.succ_le_succ (Nat.zero_le K))
            have hi_eff :
                x (i + 1) ∈ effective_domain g :=
              positive_iterate_mem_effective_domain
                htraj (Nat.succ_le_succ (Nat.zero_le i))
            have hK_obj :
                (f + g) (x (K + 1)) = (((((f + g) (x (K + 1))).toReal : ℝ)) : EReal) :=
              objective_eq_coe_toReal
                hproblem hK_eff
            have hi_obj :
                (f + g) (x (i + 1)) = (((((f + g) (x (i + 1))).toReal : ℝ)) : EReal) :=
              objective_eq_coe_toReal
                hproblem hi_eff
            have htoReal :
                ((f + g) (x (K + 1))).toReal ≤ ((f + g) (x (i + 1))).toReal := by
              exact
                EReal.toReal_le_toReal hobj
                  (by
                    rw [hK_obj]
                    exact EReal.coe_ne_bot _)
                  (by
                    rw [hi_obj]
                    exact EReal.coe_ne_top _)
            have hi_gap :
                ((f + g) (x (K + 1))).toReal - FOpt ≤
                  ((f + g) (x (i + 1))).toReal - FOpt :=
              sub_le_sub_right htoReal FOpt
            exact div_le_div_of_nonneg_right hi_gap (le_of_lt hαLf_pos)
  have hK_eff :
      x (K + 1) ∈ effective_domain g :=
    positive_iterate_mem_effective_domain
      htraj (Nat.succ_le_succ (Nat.zero_le K))
  have hK_subgrad :
      x (K + 1) ∈ subdifferential_domain ω :=
    (is_non_euclidean_proximal_gradient_trajectory_mem_domains htraj (K + 1)).2
  have hbreg_nonneg :
      0 ≤ B[ω] xStar (x (K + 1)) := by
    exact le_trans (by positivity)
      (bregmanDistance_lower_quadratic_bound_of_strongConvexOn
        hω.strongConvexOn hxStar_eff hK_eff (hω_diff (x (K + 1)) hK_subgrad))
  have hsum_upper :
      Finset.sum (Finset.range (K + 1)) gap ≤ B[ω] xStar (x 0) := by
    nlinarith [hprefix, hbreg_nonneg]
  have hgap_real :
      gap K ≤ B[ω] xStar (x 0) / (K + 1 : ℝ) := by
    have hmul :
        ((K + 1 : ℝ) * gap K) ≤ B[ω] xStar (x 0) :=
      le_trans hsum_lower hsum_upper
    exact (le_div_iff₀ (by exact_mod_cast Nat.succ_pos K)).2 <| by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hreal :
      ((f + g) (x (K + 1))).toReal - FOpt ≤
        α * (Lf : ℝ) * B[ω] xStar (x 0) / (K + 1 : ℝ) := by
    have hscaled :
        ((f + g) (x (K + 1))).toReal - FOpt ≤
          (B[ω] xStar (x 0) / (K + 1 : ℝ)) * (α * (Lf : ℝ)) := by
      exact (div_le_iff₀ hαLf_pos).1 hgap_real
    simpa [gap, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hgapE :
      (((((f + g) (x (K + 1))).toReal - FOpt : ℝ)) : EReal) ≤
        (((α * (Lf : ℝ) * B[ω] xStar (x 0) / (K + 1 : ℝ) : ℝ)) : EReal) :=
    EReal.coe_le_coe_iff.mpr hreal
  have hgap_coe :
      (((((f + g) (x (K + 1))).toReal - FOpt : ℝ)) : EReal) =
        (f + g) (x (K + 1)) - (FOpt : EReal) :=
    positive_iterate_gap_coe
      hproblem htraj (Nat.succ_le_succ (Nat.zero_le K))
  have hfinal :
      (f + g) (x (K + 1)) - (FOpt : EReal) ≤
        (((α * (Lf : ℝ) * B[ω] xStar (x 0) / (K + 1 : ℝ) : ℝ)) : EReal) := by
    rw [← hgap_coe]
    exact hgapE
  simpa [Nat.add_comm] using hfinal

end NonEuclideanProximalGradient
