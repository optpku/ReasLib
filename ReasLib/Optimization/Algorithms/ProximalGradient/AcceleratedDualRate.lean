/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.AcceleratedDual
public import ReasLib.Optimization.Algorithms.ProximalGradient.DualRate
public import ReasLib.Optimization.Algorithms.ProximalGradient.ERealDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rates for accelerated dual proximal gradient

The Lagrange dual maximization gap equals the gap for the split minimization
objective. A decreasing FISTA energy, combining a squared residual with
the momentum-weighted gap, gives a bound of
`2 L ‖y₀ - y⋆‖² / (k + 1)²` at positive indices. Strong convexity of the
primal term transfers the dual gap bound to the squared distance from
primal points recovered by argmax to a primal minimizer.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

public section

noncomputable section

universe u v

open scoped Gradient
open InnerProductSpace (toDualMap)

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)

/-- When the Lagrange dual optimum `qOpt` is attained, the gap `qOpt - q yBar` equals
the gap of the split minimization objective with optimal value `-qOpt.toReal`. -/
lemma dualObjectiveGap_eq_splitObjectiveGap
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yStar : V)
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    (yBar : V) :
    dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar =
      ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) yBar - (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) := by
  have hqOpt_ne_top : (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) ≠ ⊤ := by
    -- The optimal dual value is finite because it is attained at `yStar`.
    rw [← hyStar]
    exact
      dualObjective_ne_top
        (f := f)
        (g := g)
        (A := A)
        σ
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex
        h_problem.g_proper
        h_problem.g_convex
        yStar
  have hqOpt_ne_bot : (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) ≠ ⊥ := by
    -- Properness of the dual objective supplies a finite lower witness, so `qOpt` cannot be `⊥`.
    rcases
        exists_dualObjective_ne_bot
          (f := f)
          (g := g)
          (A := A)
          σ
          h_problem.toIsProperExtendedRealFunction
          h_problem.f_closed
          h_problem.f_strongly_convex
          h_problem.g_proper
          h_problem.g_convex with
      ⟨yWitness, hyWitness⟩
    have hyWitness_le : (dual_based_proximal_gradient_lagrange_dual_objective_primal f g A) yWitness ≤ (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) :=
      dualObjective_le_dualProblemValue (f := f) (g := g) (A := A) yWitness
    intro hqOpt_bot
    rw [hqOpt_bot] at hyWitness_le
    exact hyWitness (le_bot_iff.mp hyWitness_le)
  have hneg_qOpt_coe :
      (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) = -(dual_based_proximal_gradient_lagrange_dual_problem_value f g A) := by
    -- Coercing the finite optimal value to `ℝ` commutes with negation in `EReal`.
    simpa using congrArg Neg.neg (EReal.coe_toReal hqOpt_ne_top hqOpt_ne_bot)
  calc
    dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar =
        ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) yBar - (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) := by
      have hobjective : ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) yBar = -(dual_based_proximal_gradient_lagrange_dual_objective_primal f g A) yBar :=
        dualCompositeObjective_eq_negDualObjective
          (f := f)
          (g := g)
          (A := A)
          σ
          h_problem.toIsProperExtendedRealFunction
          h_problem.f_closed
          h_problem.f_strongly_convex
          h_problem.g_proper
          h_problem.g_convex
          yBar
      rw [hobjective, hneg_qOpt_coe]
      simp [sub_eq_add_neg, add_comm]

/-- Each accelerated dual iterate is the proximal-gradient point generated from the
extrapolated base `w n` for the real part of the smooth split term and the regularizer. -/
lemma shiftedDualExactProxPoint
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    [IsProperExtendedRealFunction (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))]
    [Fact (LowerSemicontinuous (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))]
    [Fact (is_convex_function (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))]
    {y0 : V} {y w : ℕ → V}
    (htraj : IsFastDualProximalGradientDualTrajectory
      A.toContinuousLinearMap σ
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (fun z : V ↦ ∇
          (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w)
    (n : ℕ) :
    y (n + 1) = T[(L : PosReal);
        (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal),
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))] (w n) := by
  have hsingleton :
      dual_based_proximal_gradient_dual_step
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (fun z : V ↦ ∇
          (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) (L : PosReal) (w n) =
        {T[(L : PosReal);
            (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal),
            (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))] (w n)} := by
    -- The dual step is the singleton containing the forward proximal-gradient point.
    simpa [dual_based_proximal_gradient_dual_step, proximal_gradient_step] using!
      (prox_grad_operator_eq_singleton
        (f := (fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal)))
        (g := (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
        (L := (L : PosReal))
        (x := interior_effective_domain_point_of_real
          (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal)
          (w n)))
  have hstep : y (n + 1) ∈ dual_based_proximal_gradient_dual_step
    (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
    (fun z : V ↦ ∇
      (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) (L : PosReal) (w n) :=
    htraj.dual_step n
  rw [hsingleton] at hstep
  simpa using hstep

/-- Every positive accelerated dual iterate lies in the effective domain
of the nonsmooth split term `G`. -/
lemma shiftedDualPositiveIterate_memEffectiveDomainG
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    [IsProperExtendedRealFunction (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))]
    [Fact (LowerSemicontinuous (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))]
    [Fact (is_convex_function (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))]
    {y0 : V} {y w : ℕ → V}
    (htraj : IsFastDualProximalGradientDualTrajectory
      A.toContinuousLinearMap σ
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (fun z : V ↦ ∇
          (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w)
    (n : ℕ) :
    y (n + 1) ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
  -- Read the iterate as the exact prox-gradient point and then apply the standard domain lemma.
  rw [shiftedDualExactProxPoint (f := f) (g := g) (A := A) htraj n]
  simpa using!
    (prox_grad_operator_mem_effective_domain_g
      (f := fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal))
      (g := (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
      (x := interior_effective_domain_point_of_real
        (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal)
        (w n))
      (L := (L : PosReal)))

/-- The smooth dual term `F` is finite everywhere, so its effective
domain is all of `V`. -/
lemma shiftedDualSmoothEffectiveDomain_eq_univ
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) = Set.univ := by
  ext z
  constructor
  · intro _
    simp
  · intro _
    have harg :
        A.dualMap ↑((toDualMap ℝ V) z) = ↑((toDualMap ℝ E) (A.adjoint z)) := by
      ext x
      simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_comm] using
        (LinearMap.adjoint_inner_left A x z).symm
    have hF_top :
        dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z) < ⊤ := by
      simpa [dual_based_proximal_gradient_dual_F_term, harg] using
        (dual_based_proximal_gradient_dual_F_primal_finite_valued
          (σ := σ)
          (f := f)
          (A := A)
          h_problem.toIsProperExtendedRealFunction
          h_problem.f_closed
          h_problem.f_strongly_convex
          z).2
    exact mem_effective_domain.mpr hF_top

/-- An optimal dual point has finite `G`-value on the minimization
view, hence belongs to `effective_domain G`. -/
lemma shiftedDualOptimalPoint_memEffectiveDomainG
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    {yStar : V}
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (hyStarMin :
      yStar ∈ unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))))) :
    yStar ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) :=
  hminproblem.mem_effective_domain_g_of_mem_optimalSet hyStarMin

/-- The shifted extrapolation formula rewrites the pre-step vector at
index `n` as the previous Lyapunov residual `u^n`. -/
lemma shiftedDualPrestepVector_eq_previousResidual
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    {y0 yStar : V} {y w : ℕ → V}
    (htraj : IsFastDualProximalGradientDualTrajectory
      A.toContinuousLinearMap σ
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (fun z : V ↦ ∇
          (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w)
    (n : ℕ) (hn : 1 ≤ n) :
    (fista_momentum_sequence n : ℝ) • w n -
        (yStar + (fista_momentum_sequence n - 1) • y n) =
      fista_trajectory_residual y yStar n := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  have ht_pos : 0 < fista_momentum_sequence (m + 1) := by
    exact lt_of_lt_of_le zero_lt_one (mfistaMomentum_one_le (m + 1))
  have ht_ne : fista_momentum_sequence (m + 1) ≠ 0 := ht_pos.ne'
  have hcoef_next :
      (fista_momentum_sequence (m + 1) : ℝ) *
          ((fista_momentum_sequence m - 1) / fista_momentum_sequence (m + 1)) =
        fista_momentum_sequence m - 1 := by
    field_simp [ht_ne]
  have hcoef_next' :
      (fista_momentum_sequence (1 + m) : ℝ) *
          ((fista_momentum_sequence m - 1) / fista_momentum_sequence (m + 1)) =
        fista_momentum_sequence m - 1 := by
    simpa [Nat.add_comm] using hcoef_next
  have hstep :
      w (1 + m) =
        y (1 + m) +
          ((fista_momentum_sequence m - 1) / fista_momentum_sequence (m + 1)) •
            (y (1 + m) - y m) := by
    simpa [Nat.add_comm] using htraj.momentum_step m
  -- Expand the shifted momentum step once before collapsing both scalar coefficients.
  rw [hstep]
  simp_rw [smul_add, smul_sub, smul_smul]
  simp_rw [hcoef_next']
  simp [fista_trajectory_residual, sub_eq_add_neg, add_left_comm, add_comm]
  module

/-- The split objective at the reciprocal-momentum combination of an optimizer and a
feasible iterate is bounded above by the same combination of their real objective values. -/
lemma shiftedDualCombinationObjectiveUpperBoundReal
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {y : ℕ → V} {yStar : V}
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (hyStarMin :
      yStar ∈ unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
    {n : ℕ}
    (hyEffn : y n ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :
    let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
    let θ : ℝ := (fista_momentum_sequence n)⁻¹
    let c : V := θ • yStar + (1 - θ) • y n
    (Obj c).toReal ≤
      θ * (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)) + (1 - θ) * (Obj (y n)).toReal := by
  let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
    (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
  let θ : ℝ := (fista_momentum_sequence n)⁻¹
  let c : V := θ • yStar + (1 - θ) • y n
  have hyStarEff : yStar ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) :=
    shiftedDualOptimalPoint_memEffectiveDomainG
      (f := f)
      (g := g)
      (A := A)
      hminproblem
      hyStarMin
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    -- The FISTA reciprocal is the exact convex-combination weight from the source comparison point.
    simpa [θ] using fista_momentum_sequence_inv_mem_Icc (k := n)
  have hθ_nonneg : 0 ≤ θ := hθ_mem.1
  have hone_sub_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_mem.2
  have hθ_sum : θ + (1 - θ) = 1 := by
    ring
  have hcEff : c ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
    -- Convexity of `G` keeps the shifted comparison point finite-valued.
    exact
      combo_mem_effective_domain_of_is_convex_function
        hminproblem.g_convex
        hyStarEff
        hyEffn
        hθ_mem
  have hFeff_univ :
      effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) = Set.univ :=
    shiftedDualSmoothEffectiveDomain_eq_univ
      (f := f)
      (g := g)
      (A := A)
      σ
      h_problem
  let hF_proper : IsProperExtendedRealFunction (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) := by
    refine ⟨?_, ?_⟩
    · intro z
      rw [dual_based_proximal_gradient_dual_F_primal_apply (f := f) (A := A) (y := z)]
      exact
        (dual_based_proximal_gradient_dual_F_primal_finite_valued
          (f := f)
          (A := A)
          σ
          h_problem.toIsProperExtendedRealFunction
          h_problem.f_closed
          h_problem.f_strongly_convex
          z).1
    · exact ⟨0, by rw [hFeff_univ]; simp⟩
  have hc_obj :
      Obj c = ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V c)).toReal + (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V c)).toReal : ℝ)) : EReal) := by
    simpa [Obj] using
      (IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g (hproblem := hminproblem) hcEff)
  have hyn_obj :
      Obj (y n) = ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V (y n))).toReal + (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V (y n))).toReal : ℝ)) : EReal) := by
    simpa [Obj] using
      (IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g (hproblem := hminproblem) hyEffn)
  have hc_toReal :
      (Obj c).toReal = (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V c)).toReal + (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V c)).toReal := by
    -- Rewrite the split objective on the real surface once the `G` value is known to be finite.
    rw [hc_obj, EReal.toReal_coe]
  have hyn_toReal :
      (Obj (y n)).toReal = (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V (y n))).toReal + (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V (y n))).toReal := by
    -- The iterate surface uses the same finite-value normalization.
    rw [hyn_obj, EReal.toReal_coe]
  have hyStar_toReal :
      (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yStar)).toReal + (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V yStar)).toReal = -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) := by
    have hyStar_value :
        Obj yStar = (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) :=
      IsConvexCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet
        hminproblem
        hyStarMin
    have hyStar_value' :
        ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yStar)).toReal + (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V yStar)).toReal : ℝ)) : EReal) =
          (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) := by
      rw [← hyStar_value]
      simpa [Obj] using
        (IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g (hproblem := hminproblem) hyStarEff).symm
    exact EReal.coe_eq_coe_iff.mp hyStar_value'
  have hyStarFeff : yStar ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) := by
    rw [hFeff_univ]
    simp
  have hynFeff : y n ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) := by
    rw [hFeff_univ]
    simp
  have hcFeff : c ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) := by
    rw [hFeff_univ]
    simp
  have hyStarF_val :
      dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yStar) = ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yStar)).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hyStarFeff).ne (hminproblem.f_ne_bot yStar)).symm
  have hynF_val :
      dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V (y n)) = ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V (y n))).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hynFeff).ne (hminproblem.f_ne_bot (y n))).symm
  have hcF_val :
      dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V c) = ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V c)).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hcFeff).ne (hminproblem.f_ne_bot c)).symm
  have hyStarG_val :
      dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V yStar) = ((((dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V yStar)).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hyStarEff).ne (hminproblem.g_proper.ne_bot yStar)).symm
  have hynG_val :
      dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V (y n)) = ((((dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V (y n))).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hyEffn).ne (hminproblem.g_proper.ne_bot (y n))).symm
  have hcG_val :
      dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V c) = ((((dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V c)).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hcEff).ne (hminproblem.g_proper.ne_bot c)).symm
  have hF_convexE :
      dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V c) ≤
        (θ : EReal) * dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yStar) +
          (((1 - θ : ℝ) : EReal)) * dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V (y n)) := by
    -- Convexity of the smooth term applies on the same affine segment because `F` is finite everywhere.
    simpa [c, θ, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
      ((@is_convex_function_iff_segment_ineq V _ _ _ hF_proper).mp hminproblem.f_convex)
        yStar
        hyStarFeff
        (y n)
        hynFeff
        hθ_mem
  have hF_convex :
      (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V c)).toReal ≤ θ * (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yStar)).toReal + (1 - θ) * (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V (y n))).toReal := by
    have hF_convex' : ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V c)).toReal : ℝ)) : EReal) ≤
        ((((θ * (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yStar)).toReal + (1 - θ) * (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V (y n))).toReal : ℝ)) : EReal)) := by
      rw [hcF_val, hyStarF_val, hynF_val] at hF_convexE
      simpa [EReal.coe_add, EReal.coe_mul] using hF_convexE
    exact EReal.coe_le_coe_iff.mp hF_convex'
  have hG_convexE :
      dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V c) ≤
        (θ : EReal) * dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V yStar) +
          (((1 - θ : ℝ) : EReal)) * dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V (y n)) := by
    -- Jensen's inequality for `G` is used on the identical comparison point.
    simpa [c, θ, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
      ((@is_convex_function_iff_segment_ineq V _ _ _ hminproblem.g_proper).mp hminproblem.g_convex)
        yStar
        hyStarEff
        (y n)
        hyEffn
        hθ_mem
  have hG_convex :
      (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V c)).toReal ≤ θ * (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V yStar)).toReal + (1 - θ) * (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V (y n))).toReal := by
    have hG_convex' : ((((dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V c)).toReal : ℝ)) : EReal) ≤
        ((((θ * (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V yStar)).toReal + (1 - θ) * (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V (y n))).toReal : ℝ)) : EReal)) := by
      rw [hcG_val, hyStarG_val, hynG_val] at hG_convexE
      simpa [EReal.coe_add, EReal.coe_mul] using hG_convexE
    exact EReal.coe_le_coe_iff.mp hG_convex'
  have hupper_real :
      (Obj c).toReal ≤
        θ * (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)) + (1 - θ) * (Obj (y n)).toReal := by
    -- Add the smooth and nonsmooth convexity bounds, then replace the optimizer value by `-qOpt`.
    rw [hc_toReal, hyn_toReal]
    nlinarith [hF_convex, hG_convex, hyStar_toReal]
  simpa [Obj, θ, c] using hupper_real

/-- Subtracting the next iterate value from the comparison-point upper
bound produces the real-valued gap estimate used in the raw Lyapunov balance. -/
lemma shiftedDualComparisonGapUpperBoundReal
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {y : ℕ → V} {yStar : V}
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (hyStarMin :
      yStar ∈ unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
    {n : ℕ}
    (hyEffn : y n ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :
    let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
    let FOptR : ℝ := -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    let vR : ℕ → ℝ := fun m ↦ (Obj (y m)).toReal - FOptR
    let θ : ℝ := (fista_momentum_sequence n)⁻¹
    let c : V := θ • yStar + (1 - θ) • y n
    (Obj c).toReal - (Obj (y (n + 1))).toReal ≤
      (1 - θ) * vR n - vR (n + 1) := by
  let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
    (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
  let FOptR : ℝ := -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
  let vR : ℕ → ℝ := fun m ↦ (Obj (y m)).toReal - FOptR
  let θ : ℝ := (fista_momentum_sequence n)⁻¹
  let c : V := θ • yStar + (1 - θ) • y n
  have hupper :
      (Obj c).toReal ≤
        θ * FOptR + (1 - θ) * (Obj (y n)).toReal := by
    -- Reuse the direct convex upper bound before packaging it as a gap estimate.
    simpa [Obj, FOptR, θ, c] using
      shiftedDualCombinationObjectiveUpperBoundReal
        (f := f)
        (g := g)
        (A := A)
        (σ := σ)
        (L := L)
        h_problem
        (y := y)
        (yStar := yStar)
        hminproblem
        hyStarMin
        (n := n)
        hyEffn
  have htarget :
      (Obj c).toReal - (Obj (y (n + 1))).toReal ≤
        (1 - θ) * vR n - vR (n + 1) := by
    calc
      (Obj c).toReal - (Obj (y (n + 1))).toReal ≤
          (θ * FOptR + (1 - θ) * (Obj (y n)).toReal) - (Obj (y (n + 1))).toReal := by
        linarith
      _ = (1 - θ) * vR n - vR (n + 1) := by
        simp [vR, FOptR]
        ring
  simpa [Obj, FOptR, vR, θ, c] using htarget

/-- The split dual regularizer `G` inherits properness, lower
semicontinuity, and convexity from the primal regularizer `g`. -/
lemma shiftedDualRegularizerProperties
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    IsProperExtendedRealFunction (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) ∧ LowerSemicontinuous (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) ∧ is_convex_function (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
  have hG_eq : (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) = fun z : V ↦ conjugate_function_primal g (-z) := by
    funext z
    exact dual_based_proximal_gradient_dual_G_primal_apply g z
  refine ⟨?_, ?_, ?_⟩
  · -- The regularizer properness follows from properness and convexity of the primal term.
    simpa [hG_eq] using
      (dual_based_proximal_gradient_dual_G_primal_proper
        (g := g)
        h_problem.g_proper
        h_problem.g_convex)
  · -- Lower semicontinuity is packaged together with convexity for the dual regularizer owner.
    simpa [hG_eq] using
      (dual_based_proximal_gradient_dual_G_primal_closed_and_convex (g := g)).1
  · -- The same package also provides convexity on the dual side.
    simpa [hG_eq] using
      (dual_based_proximal_gradient_dual_G_primal_closed_and_convex (g := g)).2

/-- The smooth split term `F` is finite everywhere, so it agrees with
its real-valued lift coerced back to `EReal`. -/
lemma shiftedDualSmoothTerm_eq_coeToReal
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (z : V) :
    dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z) = ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ)) : EReal) := by
  have hz_eff : z ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) := by
    rw [shiftedDualSmoothEffectiveDomain_eq_univ
      (f := f)
      (g := g)
      (A := A)
      σ
      h_problem]
    simp
  exact
    (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne (hminproblem.f_ne_bot z)).symm

/-- The split objective equals the sum of the coerced real value of its smooth summand
and its original extended-real regularizer. -/
lemma shiftedDualLiftedObjective_eqObjective
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (z : V) :
    ((fun x : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal : ℝ) : EReal)) + (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
        z =
      ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) z := by
  -- Rewrite only the smooth summand; the regularizer term is unchanged.
  calc
    ((fun x : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal : ℝ) : EReal)) + (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
        z =
      ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal) + dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
        simp [Pi.add_apply]
    _ = dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z) + dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z) := by
      rw [← shiftedDualSmoothTerm_eq_coeToReal
        (f := f) (g := g) (A := A) (σ := σ) (L := L) h_problem hminproblem z]
    _ = ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) z := by
      simp [Pi.add_apply]

/-- The admissible constant parameter `L` satisfies the B2 upper-model acceptance test
at every base point of the split dual problem. -/
lemma shiftedDualAcceptedAtBasePoint
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    [IsProperExtendedRealFunction (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))]
    [Fact (LowerSemicontinuous (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))]
    [Fact (is_convex_function (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))]
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (yBase : V) :
    proximal_gradient_backtracking_B2_accepts
      (fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal))
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
      (L : PosReal)
      (interior_effective_domain_point_of_real
        (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal)
        yBase) := by
  let yI :=
    interior_effective_domain_point_of_real
      (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal)
      yBase
  let xNext : V := T[(L : PosReal);
      (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal),
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))] yBase
  have hsmooth :
      is_l_smooth_on
        (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal)
        Set.univ
        (PosReal.toNNReal (L : PosReal)) := by
    have hsmoothInterior := hminproblem.f_toReal_smooth_on_interior_effective_domain
    -- The smooth dual term is finite everywhere, so the smoothness bound holds on `univ`.
    rw [shiftedDualSmoothEffectiveDomain_eq_univ
      (f := f) (g := g) (A := A) σ h_problem] at hsmoothInterior
    simpa using hsmoothInterior
  have hy_mem : yBase ∈ Set.univ := by simp
  have hxNext_mem : xNext ∈ Set.univ := by simp
  have hdescent :
      (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V xNext)).toReal ≤
        (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yBase)).toReal +
          inner ℝ (∇ (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal) yBase) (xNext - yBase) +
          ((L : ℝ) / 2) * ‖xNext - yBase‖ ^ (2 : ℕ) := by
    -- Global smoothness supplies the real-valued upper model at the chosen base point.
    simpa [xNext, yI, PosReal.coe_toNNReal, norm_sub_rev] using
      (is_l_smooth_on_descent_lemma convex_univ hsmooth hy_mem hxNext_mem)
  -- Repackage the real upper-model inequality as the owner-level B2 acceptance predicate.
  refine
    (proximal_gradient_backtracking_B2_accepts_iff
      (fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal))
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
      (L : PosReal)
      yI).2 ?_
  exact EReal.coe_le_coe_iff.mpr <| by
    simpa [xNext, yI, Function.toEReal, add_assoc] using! hdescent

/-- Convexity of the smooth split term makes the linearization defect of its real
representative nonnegative at every comparison point and base point. -/
lemma shiftedDualLinearizationDefectNonneg
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (xPoint yPoint : V) :
    (0 : EReal) ≤
      ℓ[(fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal)), xPoint,
        interior_effective_domain_point_of_real (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal) yPoint] := by
  let yI : interior (effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))) := by
    refine ⟨yPoint, ?_⟩
    rw [shiftedDualSmoothEffectiveDomain_eq_univ
      (f := f) (g := g) (A := A) σ h_problem]
    simp
  have hxPoint_eff : xPoint ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) := by
    rw [shiftedDualSmoothEffectiveDomain_eq_univ
      (f := f) (g := g) (A := A) σ h_problem]
    simp
  have hdefect :
      (0 : EReal) ≤ ℓ[(fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)), xPoint, yI] := by
    -- Convexity of the smooth split term gives the same supporting-hyperplane defect bound.
    exact
      convexLinearizationDefect_nonneg
        (hproblem := hminproblem)
        hxPoint_eff
        yI
  have hxPoint_coe :
      dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V xPoint) = ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V xPoint)).toReal : ℝ)) : EReal) :=
    shiftedDualSmoothTerm_eq_coeToReal
      (f := f) (g := g) (A := A) (σ := σ) (L := L) h_problem hminproblem xPoint
  have hyPoint_coe :
      dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yPoint) = ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yPoint)).toReal : ℝ)) : EReal) :=
    shiftedDualSmoothTerm_eq_coeToReal
      (f := f) (g := g) (A := A) (σ := σ) (L := L) h_problem hminproblem yPoint
  have hdefect' := hdefect
  rw [prox_gradient_linearization_defect_eq] at hdefect'
  have hyI_coe :
      (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) ↑yI = ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yPoint)).toReal : ℝ)) : EReal) := by
    simpa [yI] using hyPoint_coe
  have hxPoint_coe' :
      dual_based_proximal_gradient_dual_F_term f A ↑((toDualMap ℝ V) xPoint) =
        ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V xPoint)).toReal : ℝ)) : EReal) := by
    simpa using hxPoint_coe
  have hyI_coe' :
      dual_based_proximal_gradient_dual_F_term f A ↑((toDualMap ℝ V) ↑yI) =
        ((((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V yPoint)).toReal : ℝ)) : EReal) := by
    simpa [yI] using hyI_coe
  rw [hxPoint_coe', hyI_coe'] at hdefect'
  -- The lifted smooth-term spelling evaluates to the same real defect at the same base point.
  simpa [yI, interior_effective_domain_point_of_real, prox_gradient_linearization_defect_eq,
    Function.toEReal, EReal.coe_sub] using
    hdefect'

/-- Once the comparison point has finite `G`-value, the fundamental
prox-gradient inequality can be read directly on the real line. -/
lemma shiftedDualProxGapRealOfFiniteValues
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    [IsProperExtendedRealFunction (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))]
    [Fact (LowerSemicontinuous (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))]
    [Fact (is_convex_function (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))]
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (xPoint yPoint : V)
    (hxPoint : xPoint ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
    (hmodel :
      proximal_gradient_backtracking_B2_accepts
        (fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (L : PosReal)
        (interior_effective_domain_point_of_real
          (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal)
          yPoint)) :
    let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
    let zPlus : V := T[(L : PosReal);
        (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal),
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))] yPoint
    ((L : ℝ) / 2) * ‖xPoint - zPlus‖ ^ (2 : ℕ) -
        ((L : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) ≤
      (Obj xPoint).toReal - (Obj zPlus).toReal := by
  let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
    (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
  let ObjLift :=
    ((fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal)) + (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
  let yI :=
    interior_effective_domain_point_of_real
      (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal)
      yPoint
  let zPlus : V := T[(L : PosReal);
      (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal),
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))] yPoint
  have hzPlus :
      zPlus ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
    -- The prox-gradient step from the dual base point always lands in `effective_domain G`.
    simpa [zPlus, yI, prox_gradient_operator_apply] using!
      (prox_grad_operator_mem_effective_domain_g
        (f := fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal))
        (g := (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
        (x := yI)
        (L := (L : PosReal)))
  have hfund :
      ((((L : ℝ) / 2) * ‖xPoint - zPlus‖ ^ (2 : ℕ) -
            ((L : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) : ℝ) : EReal) +
          ℓ[(fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal)), xPoint, yI] ≤
        ObjLift xPoint - ObjLift zPlus := by
    -- Specialize the fundamental prox-gradient inequality at the comparison point `xPoint`.
    simpa [ObjLift, zPlus, yI] using!
      (fundamental_prox_grad_inequality
        (f := fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal))
        (g := (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
        (x := xPoint)
        (y := yI)
        (L := (L : PosReal))
        hmodel)
  have hlin_nonneg :
      (0 : EReal) ≤
        ℓ[(fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal)), xPoint, yI] := by
    -- Convexity of the smooth dual term lets us drop the linearization defect.
    simpa [yI] using
      shiftedDualLinearizationDefectNonneg
        (f := f)
        (g := g)
        (A := A)
        (σ := σ)
        (L := L)
        h_problem
        hminproblem
        xPoint
        yPoint
  have hgapE :
      ((((L : ℝ) / 2) * ‖xPoint - zPlus‖ ^ (2 : ℕ) -
            ((L : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        ObjLift xPoint - ObjLift zPlus := by
    have hinsert :
        ((((L : ℝ) / 2) * ‖xPoint - zPlus‖ ^ (2 : ℕ) -
              ((L : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
          ((((L : ℝ) / 2) * ‖xPoint - zPlus‖ ^ (2 : ℕ) -
                ((L : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) : ℝ) : EReal) +
            ℓ[(fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal)), xPoint, yI] := by
      simpa [zero_add, add_assoc, add_left_comm, add_comm] using
        add_le_add_left hlin_nonneg
          ((((L : ℝ) / 2) * ‖xPoint - zPlus‖ ^ (2 : ℕ) -
              ((L : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) : ℝ) : EReal)
    exact le_trans hinsert hfund
  have hObjLift_eq (z : V) : ObjLift z = Obj z :=
    shiftedDualLiftedObjective_eqObjective
      (f := f) (g := g) (A := A) (L := L) h_problem hminproblem z
  rw [hObjLift_eq xPoint, hObjLift_eq zPlus] at hgapE
  have hObj_coe (z : V)
      (hz : z ∈ effective_domain
        (fun w : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V w))) :
      Obj z = ((Obj z).toReal : EReal) := by
    have hvalue :
        Obj z =
          (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal +
            (dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)).toReal : ℝ) :
            EReal) :=
      IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
        (hproblem := hminproblem) hz
    rw [hvalue, EReal.toReal_coe]
  rw [hObj_coe xPoint hxPoint, hObj_coe zPlus hzPlus, ← EReal.coe_sub] at hgapE
  exact EReal.coe_le_coe_iff.mp hgapE

/-- The real objective drop from the reciprocal-momentum comparison point to the next
iterate bounds the scaled difference of squared distances to that iterate and its base `w n`. -/
lemma shiftedDualGapToComparisonAtWReal
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {y0 : V} {y w : ℕ → V}
    (htraj : IsFastDualProximalGradientDualTrajectory
      A.toContinuousLinearMap σ
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (fun z : V ↦ ∇
          (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w)
    {yStar : V}
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (hyStarMin :
      yStar ∈ unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
    {n : ℕ}
    (hn : 1 ≤ n)
    (hyEffn : y n ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :
    let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
    let θ : ℝ := (fista_momentum_sequence n)⁻¹
    let c : V := θ • yStar + (1 - θ) • y n
    ((L : ℝ) / 2) * ‖c - y (n + 1)‖ ^ (2 : ℕ) -
        ((L : ℝ) / 2) * ‖c - w n‖ ^ (2 : ℕ) ≤
      (Obj c).toReal - (Obj (y (n + 1))).toReal := by
  let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
    (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
  let θ : ℝ := (fista_momentum_sequence n)⁻¹
  let c : V := θ • yStar + (1 - θ) • y n
  have hyStarEff : yStar ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) :=
    shiftedDualOptimalPoint_memEffectiveDomainG
      (f := f)
      (g := g)
      (A := A)
      (L := L)
      hminproblem
      hyStarMin
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    -- The comparison point uses the standard reciprocal momentum weight.
    simpa [θ] using fista_momentum_sequence_inv_mem_Icc (k := n)
  have hcEff : c ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
    -- Convexity of `G` keeps the comparison point finite-valued.
    exact
      combo_mem_effective_domain_of_is_convex_function
        hminproblem.g_convex
        hyStarEff
        hyEffn
        hθ_mem
  -- Local instance justification (proof-local temporary data): B2 acceptance and the gap use T, which requires properness of the split regularizer.
  letI : IsProperExtendedRealFunction (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) :=
    hminproblem.g_proper
  -- Local instance justification (proof-local temporary data): B2 acceptance and the gap use T, which requires lower semicontinuity of the split regularizer.
  letI : Fact (LowerSemicontinuous (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :=
    ⟨hminproblem.g_closed⟩
  -- Local instance justification (proof-local temporary data): B2 acceptance and the gap use T, which requires convexity of the split regularizer.
  letI : Fact (is_convex_function (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :=
    ⟨hminproblem.g_convex⟩
  have haccept :
      proximal_gradient_backtracking_B2_accepts
        (fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (L : PosReal)
        (interior_effective_domain_point_of_real
          (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal)
          (w n)) :=
    shiftedDualAcceptedAtBasePoint
      (f := f)
      (g := g)
      (A := A)
      (σ := σ)
      (L := L)
      h_problem
      hminproblem
      (w n)
  -- Specialize the finite-value prox-gap estimate at the shifted comparison point `c_n`.
  simpa [Obj, θ, c,
    shiftedDualExactProxPoint (f := f) (g := g) (A := A) htraj n] using
    (shiftedDualProxGapRealOfFiniteValues
      (f := f)
      (g := g)
      (A := A)
      (σ := σ)
      (L := L)
      h_problem
      hminproblem
      (xPoint := c)
      (yPoint := w n)
      hcEff
      haccept)

/-- Scaling the accepted comparison-point bound by the squared FISTA momentum bounds
the next residual energy and objective gap by the pre-step vector and previous gap. -/
lemma shiftedDualRawBalanceReal
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {y0 : V} {y w : ℕ → V}
    (htraj : IsFastDualProximalGradientDualTrajectory
      A.toContinuousLinearMap σ
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (fun z : V ↦ ∇
          (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w)
    {yStar : V}
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (hyStarMin :
      yStar ∈ unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
    {n : ℕ}
    (hn : 1 ≤ n)
    (hyEffn : y n ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :
    let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
    let FOptR : ℝ := -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    let vR : ℕ → ℝ := fun m ↦ (Obj (y m)).toReal - FOptR
    let pre : V :=
      (fista_momentum_sequence n : ℝ) • w n -
        (yStar + (fista_momentum_sequence n - 1) • y n)
    ‖fista_trajectory_residual y yStar (n + 1)‖ ^ (2 : ℕ) +
        (2 / (L : ℝ)) * fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) ≤
      ‖pre‖ ^ (2 : ℕ) +
        (2 / (L : ℝ)) *
          (fista_momentum_sequence n ^ (2 : ℕ) - fista_momentum_sequence n) * vR n := by
  let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
    (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
  let FOptR : ℝ := -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
  let vR : ℕ → ℝ := fun m ↦ (Obj (y m)).toReal - FOptR
  let θ : ℝ := (fista_momentum_sequence n)⁻¹
  let c : V := θ • yStar + (1 - θ) • y n
  let pre : V :=
    (fista_momentum_sequence n : ℝ) • w n -
      (yStar + (fista_momentum_sequence n - 1) • y n)
  let t : ℝ := fista_momentum_sequence n
  have hgap :
      ((L : ℝ) / 2) * ‖c - y (n + 1)‖ ^ (2 : ℕ) -
          ((L : ℝ) / 2) * ‖c - w n‖ ^ (2 : ℕ) ≤
        (1 - θ) * vR n - vR (n + 1) := by
    exact
      le_trans
        (shiftedDualGapToComparisonAtWReal
          (f := f)
          (g := g)
          (A := A)
          (σ := σ)
          (L := L)
          h_problem
          htraj
          hminproblem
          hyStarMin
          (n := n)
          hn
          hyEffn)
        (shiftedDualComparisonGapUpperBoundReal
          (f := f)
          (g := g)
          (A := A)
          (σ := σ)
          (L := L)
          h_problem
          (y := y)
          (yStar := yStar)
          hminproblem
          hyStarMin
          (n := n)
          hyEffn)
  have hL_pos : 0 < (L : ℝ) := (L : PosReal).2
  have ht_pos : 0 < t := by
    simpa [t] using lt_of_lt_of_le zero_lt_one (mfistaMomentum_one_le n)
  have hscaled :
      (2 / (L : ℝ)) * t ^ (2 : ℕ) *
          (((L : ℝ) / 2) * ‖c - y (n + 1)‖ ^ (2 : ℕ) -
            ((L : ℝ) / 2) * ‖c - w n‖ ^ (2 : ℕ)) ≤
        (2 / (L : ℝ)) * t ^ (2 : ℕ) * ((1 - θ) * vR n - vR (n + 1)) := by
    exact mul_le_mul_of_nonneg_left hgap (by positivity)
  have hresidual_vec :
      t • (y (n + 1) - c) =
        fista_trajectory_residual y yStar (n + 1) := by
    -- Clear the reciprocal comparison-point coefficient at the next iterate.
    simpa [t, c, fista_trajectory_residual] using
      (fista_smul_sub_comparison_point
        (y := y)
        (yStar := yStar)
        (point := y (n + 1))
        (k := n))
  have hpre_vec :
      t • (w n - c) = pre := by
    -- The same affine rewrite identifies the pre-step vector at the base point `w n`.
    simpa [t, c, pre] using
      (fista_smul_sub_comparison_point
        (y := y)
        (yStar := yStar)
        (point := w n)
        (k := n))
  have hresidual_norm :
      ‖fista_trajectory_residual y yStar (n + 1)‖ ^ (2 : ℕ) =
        t ^ (2 : ℕ) * ‖c - y (n + 1)‖ ^ (2 : ℕ) := by
    -- Squaring the cleared vector identity rewrites the comparison norm to the residual norm.
    rw [← hresidual_vec, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), norm_sub_rev]
    ring
  have hpre_norm :
      ‖pre‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * ‖c - w n‖ ^ (2 : ℕ) := by
    -- The pre-step norm is the same scaled comparison norm at the base point `w n`.
    rw [← hpre_vec, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), norm_sub_rev]
    ring
  have hθ_coeff :
      t ^ (2 : ℕ) * (1 - θ) = t ^ (2 : ℕ) - t := by
    -- The reciprocal momentum weight is exactly `1 / t_n`.
    have hθ :
        t * θ = 1 := by
      dsimp [t, θ]
      exact mul_inv_cancel₀ ht_pos.ne'
    nlinarith
  have hscaled' :
      ‖fista_trajectory_residual y yStar (n + 1)‖ ^ (2 : ℕ) - ‖pre‖ ^ (2 : ℕ) ≤
        (2 / (L : ℝ)) * (t ^ (2 : ℕ) - t) * vR n -
          (2 / (L : ℝ)) * t ^ (2 : ℕ) * vR (n + 1) := by
    have hleft :
        (2 / (L : ℝ)) * t ^ (2 : ℕ) *
            (((L : ℝ) / 2) * ‖c - y (n + 1)‖ ^ (2 : ℕ) -
              ((L : ℝ) / 2) * ‖c - w n‖ ^ (2 : ℕ)) =
          ‖fista_trajectory_residual y yStar (n + 1)‖ ^ (2 : ℕ) - ‖pre‖ ^ (2 : ℕ) := by
      calc
        (2 / (L : ℝ)) * t ^ (2 : ℕ) *
            (((L : ℝ) / 2) * ‖c - y (n + 1)‖ ^ (2 : ℕ) -
              ((L : ℝ) / 2) * ‖c - w n‖ ^ (2 : ℕ)) =
          t ^ (2 : ℕ) * ‖c - y (n + 1)‖ ^ (2 : ℕ) -
            t ^ (2 : ℕ) * ‖c - w n‖ ^ (2 : ℕ) := by
            field_simp [hL_pos.ne']
        _ = ‖fista_trajectory_residual y yStar (n + 1)‖ ^ (2 : ℕ) - ‖pre‖ ^ (2 : ℕ) := by
            rw [← hresidual_norm, ← hpre_norm]
    have hright :
        (2 / (L : ℝ)) * t ^ (2 : ℕ) * ((1 - θ) * vR n - vR (n + 1)) =
          (2 / (L : ℝ)) * (t ^ (2 : ℕ) - t) * vR n -
            (2 / (L : ℝ)) * t ^ (2 : ℕ) * vR (n + 1) := by
      calc
        (2 / (L : ℝ)) * t ^ (2 : ℕ) * ((1 - θ) * vR n - vR (n + 1)) =
          (2 / (L : ℝ)) * (t ^ (2 : ℕ) * (1 - θ) * vR n - t ^ (2 : ℕ) * vR (n + 1)) := by
            ring
        _ = (2 / (L : ℝ)) * ((t ^ (2 : ℕ) - t) * vR n - t ^ (2 : ℕ) * vR (n + 1)) := by
            rw [hθ_coeff]
        _ = (2 / (L : ℝ)) * (t ^ (2 : ℕ) - t) * vR n -
              (2 / (L : ℝ)) * t ^ (2 : ℕ) * vR (n + 1) := by
            ring
    rw [hleft, hright] at hscaled
    exact hscaled
  -- Move the scaled next-step gap to the left and the predecessor packet to the right.
  nlinarith [hscaled']

/-- The first positive Lyapunov energy is controlled directly by the
initial distance to the optimizer. -/
lemma shiftedDualInitialEnergyBound
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {y0 : V} {y w : ℕ → V}
    (htraj : IsFastDualProximalGradientDualTrajectory
      A.toContinuousLinearMap σ
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (fun z : V ↦ ∇
          (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w)
    {yStar : V}
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (hyStarMin :
      yStar ∈ unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))))) :
    let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
    let FOptR : ℝ := -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    let vR : ℕ → ℝ := fun m ↦ (Obj (y m)).toReal - FOptR
    ‖fista_trajectory_residual y yStar 1‖ ^ (2 : ℕ) +
        (2 / (L : ℝ)) * vR 1 ≤
      ‖y0 - yStar‖ ^ (2 : ℕ) := by
  let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
    (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
  let FOptR : ℝ := -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
  let vR : ℕ → ℝ := fun m ↦ (Obj (y m)).toReal - FOptR
  have hyStarEff : yStar ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) :=
    shiftedDualOptimalPoint_memEffectiveDomainG
      (f := f)
      (g := g)
      (A := A)
      (L := L)
      hminproblem
      hyStarMin
  have hObj_star :
      Obj yStar = (FOptR : EReal) :=
    hminproblem.objective_eq_optimalValue_of_mem_optimalSet hyStarMin
  have hObj_star_toReal :
      (Obj yStar).toReal = FOptR := by
    rw [hObj_star]
    simp [FOptR]
  have hgap0' :
      ((L : ℝ) / 2) * ‖yStar - y 1‖ ^ (2 : ℕ) -
          ((L : ℝ) / 2) * ‖yStar - y0‖ ^ (2 : ℕ) ≤
        FOptR - (Obj (y 1)).toReal := by
    -- Local instance justification (proof-local temporary data): B2 acceptance and the gap use T, which requires properness of the split regularizer.
    letI : IsProperExtendedRealFunction (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) :=
      hminproblem.g_proper
    -- Local instance justification (proof-local temporary data): B2 acceptance and the gap use T, which requires lower semicontinuity of the split regularizer.
    letI : Fact (LowerSemicontinuous (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :=
      ⟨hminproblem.g_closed⟩
    -- Local instance justification (proof-local temporary data): B2 acceptance and the gap use T, which requires convexity of the split regularizer.
    letI : Fact (is_convex_function (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :=
      ⟨hminproblem.g_convex⟩
    have haccept :
        proximal_gradient_backtracking_B2_accepts
          (fun z : V ↦ (((dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal : ℝ) : EReal))
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
          (L : PosReal)
          (interior_effective_domain_point_of_real
            (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal)
            y0) :=
      shiftedDualAcceptedAtBasePoint
        (f := f)
        (g := g)
        (A := A)
        (σ := σ)
        (L := L)
        h_problem
        hminproblem
        y0
    have hy1_eq :
        y 1 =
          T[(L : PosReal);
              (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal),
              (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))] y0 := by
      simpa [htraj.w_zero] using shiftedDualExactProxPoint (f := f) (g := g) (A := A) htraj 0
    -- Specialize the finite-value prox-gap estimate at the optimizer and rewrite the optimal value.
    have hprox_gap :=
      shiftedDualProxGapRealOfFiniteValues
        (f := f)
        (g := g)
        (A := A)
        (σ := σ)
        (L := L)
        h_problem
        hminproblem
        (xPoint := yStar)
        (yPoint := y0)
        hyStarEff
        haccept
    change
      ((L : ℝ) / 2) * ‖yStar -
            T[(L : PosReal);
                (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal),
                (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))] y0‖ ^ (2 : ℕ) -
          ((L : ℝ) / 2) * ‖yStar - y0‖ ^ (2 : ℕ) ≤
        (Obj yStar).toReal -
          (Obj (T[(L : PosReal);
              (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal),
              (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))] y0)).toReal at hprox_gap
    rw [hObj_star_toReal, ← hy1_eq] at hprox_gap
    exact hprox_gap
  have hgap0 :
      ((L : ℝ) / 2) * ‖yStar - y 1‖ ^ (2 : ℕ) ≤
        -vR 1 + ((L : ℝ) / 2) * ‖yStar - y0‖ ^ (2 : ℕ) := by
    nlinarith [hgap0']
  have hgap :
      ((L : ℝ) / 2) * ‖yStar - y 1‖ ^ (2 : ℕ) -
          ((L : ℝ) / 2) * ‖yStar - y0‖ ^ (2 : ℕ) ≤
        -vR 1 := by
    nlinarith [hgap0]
  have hL_pos : 0 < (L : ℝ) := (L : PosReal).2
  have hresidual_one :
      fista_trajectory_residual y yStar 1 = y 1 - yStar := by
    -- The first momentum value is `t₀ = 1`, so the first residual is just `y¹ - y*`.
    simp [fista_trajectory_residual]
  have hseed :
      ((L : ℝ) / 2) * ‖fista_trajectory_residual y yStar 1‖ ^ (2 : ℕ) + vR 1 ≤
        ((L : ℝ) / 2) * ‖y0 - yStar‖ ^ (2 : ℕ) := by
    have hgap_norm :
        ((L : ℝ) / 2) * ‖fista_trajectory_residual y yStar 1‖ ^ (2 : ℕ) -
            ((L : ℝ) / 2) * ‖y0 - yStar‖ ^ (2 : ℕ) ≤
          -vR 1 := by
      simpa [hresidual_one, norm_sub_rev] using hgap
    nlinarith [hgap_norm]
  have hseed' :
      (L : ℝ) * ‖fista_trajectory_residual y yStar 1‖ ^ (2 : ℕ) + 2 * vR 1 ≤
        (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) := by
    nlinarith [hseed]
  have hseed_scaled :
      ‖fista_trajectory_residual y yStar 1‖ ^ (2 : ℕ) +
          (2 / (L : ℝ)) * vR 1 ≤
        ‖y0 - yStar‖ ^ (2 : ℕ) := by
    have hmul :
        (L : ℝ) *
            (‖fista_trajectory_residual y yStar 1‖ ^ (2 : ℕ) +
              (2 / (L : ℝ)) * vR 1) ≤
          (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) := by
      have hleft :
          (L : ℝ) *
              (‖fista_trajectory_residual y yStar 1‖ ^ (2 : ℕ) +
                (2 / (L : ℝ)) * vR 1) =
            (L : ℝ) * ‖fista_trajectory_residual y yStar 1‖ ^ (2 : ℕ) + 2 * vR 1 := by
        field_simp [hL_pos.ne']
      rw [hleft]
      exact hseed'
    nlinarith [hmul, hL_pos]
  exact hseed_scaled

/-- The accelerated dual Lyapunov energy decreases at each positive iterate with finite
regularizer value. The energy combines the squared residual and a momentum-weighted gap. -/
lemma shiftedDualLyapunovEnergyStep
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {y0 : V} {y w : ℕ → V}
    (htraj : IsFastDualProximalGradientDualTrajectory
      A.toContinuousLinearMap σ
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (fun z : V ↦ ∇
          (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w)
    {yStar : V}
    (hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)))
    (hyStarMin :
      yStar ∈ unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
    {n : ℕ}
    (hn : 1 ≤ n)
    (hyEffn : y n ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) :
    let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
    let FOptR : ℝ := -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    let vR : ℕ → ℝ := fun m ↦ (Obj (y m)).toReal - FOptR
    ‖fista_trajectory_residual y yStar (n + 1)‖ ^ (2 : ℕ) +
        (2 / (L : ℝ)) * fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) ≤
      ‖fista_trajectory_residual y yStar n‖ ^ (2 : ℕ) +
        (2 / (L : ℝ)) * fista_momentum_sequence (n - 1) ^ (2 : ℕ) * vR n := by
  let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
    (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
  let FOptR : ℝ := -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
  let vR : ℕ → ℝ := fun m ↦ (Obj (y m)).toReal - FOptR
  have hquad :
      fista_momentum_sequence n ^ (2 : ℕ) - fista_momentum_sequence n =
        fista_momentum_sequence (n - 1) ^ (2 : ℕ) := by
    rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
    simpa [Nat.add_comm] using mfistaMomentum_sq_sub_eq_prev_sq m
  -- Rewrite the pre-step packet to the previous residual and collapse the momentum coefficient.
  simpa [Obj, FOptR, vR, hquad,
    shiftedDualPrestepVector_eq_previousResidual
      (f := f) (g := g) (A := A) (L := L) htraj n hn] using
    (shiftedDualRawBalanceReal
      (f := f)
      (g := g)
      (A := A)
      (σ := σ)
      (L := L)
      h_problem
      htraj
      hminproblem
      hyStarMin
      (n := n)
      hn
      hyEffn)

/-- At every positive index `k` of an accelerated dual trajectory, the gap of the split
minimization objective is at most `2 L ‖y0 - yStar‖² / (k + 1)²` for any dual maximizer `yStar`. -/
lemma shiftedDualSplitObjectiveGap_le
    (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y0 : V) (y w : ℕ → V)
    (htraj : IsFastDualProximalGradientDualTrajectory A.toContinuousLinearMap σ
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
      (fun z : V ↦ ∇
        (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w)
    (yStar : V)
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    (k : ℕ) (hk : 1 ≤ k) :
    ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
        (y k) - (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) ≤
      ((2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) /
          ((k + 1 : ℝ) ^ (2 : ℕ)) : ℝ) : EReal) := by
  let hminproblem :
      IsConvexCompositeSmoothMinimizationProblem
        (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z))
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
          (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))))
        (-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A))
        (PosReal.toNNReal (L : PosReal)) :=
    dualMinimizationView_isConvexCompositeSmoothMinimizationProblem
      (f := f)
      (g := g)
      (A := A)
      σ
      h_problem.toIsProperExtendedRealFunction
      h_problem.f_closed
      h_problem.f_strongly_convex
      h_problem.g_proper
      h_problem.g_convex
      L
      hyStar
  have hyStarMin :
      yStar ∈ unconstrained_problem_solutions (((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))) :=
    optimalDualPoint_mem_unconstrainedSolutionsMinimizationView
      (f := f)
      (g := g)
      (A := A)
      σ
      h_problem.toIsProperExtendedRealFunction
      h_problem.f_closed
      h_problem.f_strongly_convex
      h_problem.g_proper
      h_problem.g_convex
      hyStar
  let Obj := ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
    (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
  let FOptR : ℝ := -EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
  let vR : ℕ → ℝ := fun m ↦ (Obj (y m)).toReal - FOptR
  let energy : ℕ → ℝ := fun m ↦
    ‖fista_trajectory_residual y yStar m‖ ^ (2 : ℕ) +
      (2 / (L : ℝ)) * fista_momentum_sequence (m - 1) ^ (2 : ℕ) * vR m
  have hyEffPos : ∀ m : ℕ, 1 ≤ m → y m ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
    intro m hm
    rcases Nat.exists_eq_add_of_le hm with ⟨j, rfl⟩
    simpa [Nat.add_comm] using
      (@shiftedDualPositiveIterate_memEffectiveDomainG _ _ _ _ _ _ _ _
        f g A σ L hminproblem.g_proper ⟨hminproblem.g_closed⟩
        ⟨hminproblem.g_convex⟩ _ _ _ htraj j)
  have hbase :
      energy 1 ≤ ‖y0 - yStar‖ ^ (2 : ℕ) := by
    -- The first positive energy is controlled directly by the initial distance.
    simpa [energy, Obj, FOptR, vR] using
      (shiftedDualInitialEnergyBound
        (f := f)
        (g := g)
        (A := A)
        (σ := σ)
        (L := L)
        h_problem
        htraj
        hminproblem
        hyStarMin)
  have hstep :
      ∀ m : ℕ, 1 ≤ m → energy (m + 1) ≤ energy m := by
    intro m hm
    -- Each positive Lyapunov packet decreases by the one-step energy inequality.
    simpa [energy, Obj, FOptR, vR] using
      (shiftedDualLyapunovEnergyStep
        (f := f)
        (g := g)
        (A := A)
        (σ := σ)
        (L := L)
        h_problem
        htraj
        hminproblem
        hyStarMin
        (n := m)
        hm
        (hyEffPos m hm))
  have henergySucc : ∀ j : ℕ, energy (j + 1) ≤ ‖y0 - yStar‖ ^ (2 : ℕ) := by
    intro j
    induction j with
    | zero =>
        simpa using hbase
    | succ j ih =>
        have hstep' : energy (j + 2) ≤ energy (j + 1) := by
          have hj_pos : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
          simpa [Nat.add_assoc] using hstep (j + 1) hj_pos
        exact le_trans hstep' ih
  rcases Nat.exists_eq_add_of_le hk with ⟨j, rfl⟩
  have hyEffk : y (j + 1) ∈ effective_domain (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) := by
    exact hyEffPos (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
  have henergy :
      energy (j + 1) ≤ ‖y0 - yStar‖ ^ (2 : ℕ) := henergySucc j
  have hnorm_nonneg :
      0 ≤ ‖fista_trajectory_residual y yStar (j + 1)‖ ^ (2 : ℕ) := by
    positivity
  have hL_pos : 0 < (L : ℝ) := (L : PosReal).2
  have hvR_nonneg : 0 ≤ vR (j + 1) := by
    exact sub_nonneg.mpr (toReal_ge_FOpt_of_memEffectiveDomainG (hproblem := hminproblem) hyEffk)
  have htk_lower :
      ((j : ℝ) + 2) / 2 ≤ fista_momentum_sequence j := by
    exact
      fista_momentum_sequence_lower_bound
        fista_momentum_sequence_zero
        fista_momentum_sequence_succ
        j
  have hscaled_gap :
      (2 / (L : ℝ)) * fista_momentum_sequence j ^ (2 : ℕ) * vR (j + 1) ≤
        ‖y0 - yStar‖ ^ (2 : ℕ) := by
    -- Discard the nonnegative residual term from the Lyapunov energy packet.
    exact le_trans (le_add_of_nonneg_left hnorm_nonneg) henergy
  have hmid_nonneg : 0 ≤ ((j : ℝ) + 2) / 2 := by
    positivity
  have htk_nonneg : 0 ≤ fista_momentum_sequence j := by
    exact le_trans hmid_nonneg htk_lower
  have hsq_lower :
      (((j : ℝ) + 2) / 2) ^ (2 : ℕ) ≤ fista_momentum_sequence j ^ (2 : ℕ) := by
    nlinarith [htk_lower, htk_nonneg]
  have hscaled_lower :
      (2 / (L : ℝ)) * (((j : ℝ) + 2) / 2) ^ (2 : ℕ) * vR (j + 1) ≤
        (2 / (L : ℝ)) * fista_momentum_sequence j ^ (2 : ℕ) * vR (j + 1) := by
    have hcoeff_nonneg : 0 ≤ (2 / (L : ℝ)) := by
      positivity
    have hmul :
        (((j : ℝ) + 2) / 2) ^ (2 : ℕ) * vR (j + 1) ≤
          fista_momentum_sequence j ^ (2 : ℕ) * vR (j + 1) := by
      exact mul_le_mul_of_nonneg_right hsq_lower hvR_nonneg
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left hmul hcoeff_nonneg)
  have hscaled_mid :
      (2 / (L : ℝ)) * (((j : ℝ) + 2) / 2) ^ (2 : ℕ) * vR (j + 1) ≤
        ‖y0 - yStar‖ ^ (2 : ℕ) := by
    exact le_trans hscaled_lower hscaled_gap
  have hgap_real :
      vR (j + 1) ≤
        2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / (((j : ℝ) + 2) ^ (2 : ℕ)) := by
    -- Compare the momentum factor with `((j + 2) / 2)^2` before clearing the scalar coefficient.
    have hcoef_pos :
        0 < (2 / (L : ℝ)) * (((j : ℝ) + 2) / 2) ^ (2 : ℕ) := by
      positivity
    have hgap_div :
        vR (j + 1) ≤
          ‖y0 - yStar‖ ^ (2 : ℕ) /
            ((2 / (L : ℝ)) * (((j : ℝ) + 2) / 2) ^ (2 : ℕ)) := by
      exact (le_div_iff₀ hcoef_pos).2 <| by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled_mid
    have hj_sq_ne : (((j : ℝ) + 2) ^ (2 : ℕ)) ≠ 0 := by
      positivity
    have hcoef_simplify :
        ‖y0 - yStar‖ ^ (2 : ℕ) /
            ((2 / (L : ℝ)) * (((j : ℝ) + 2) / 2) ^ (2 : ℕ)) =
          2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / (((j : ℝ) + 2) ^ (2 : ℕ)) := by
      field_simp [hL_pos.ne', hj_sq_ne]
    simpa [hcoef_simplify] using hgap_div
  have hgap_ereal :
      ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))) (y (j + 1)) - (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) ≤
        ((2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) /
            (((j : ℝ) + 2) ^ (2 : ℕ)) : ℝ) : EReal) := by
    -- Rewrite the split-objective gap to its real representative and insert the `O(1/k^2)` bound.
    rw [← objectiveMinusFOpt_eq_coe_sub_toReal_of_memEffectiveDomainG (hproblem := hminproblem) hyEffk]
    exact_mod_cast hgap_real
  simpa [Nat.cast_add, Nat.cast_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    add_comm, add_left_comm, add_assoc, one_add_one_eq_two] using hgap_ereal

/-- For an accelerated dual trajectory with admissible constant parameter `L`, the
Lagrange dual objective gap at every positive index `k` is at most
`2 L ‖y0 - yStar‖² / (k + 1)²` for every dual maximizer `yStar`. -/
theorem fast_dual_proximal_gradient_dual_objective_gap_le_of_dual_trajectory
    (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y0 : V) (y w : ℕ → V)
    (htraj : IsFastDualProximalGradientDualTrajectory A.toContinuousLinearMap σ
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
      (fun z : V ↦ ∇
        (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w)
    (yStar : V)
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    (k : ℕ) (hk : 1 ≤ k) :
    dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A (y k) ≤
      ((2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) /
          ((k + 1 : ℝ) ^ (2 : ℕ)) : ℝ) : EReal) := by
  have hgap :
      ((fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) +
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)))
          (y k) -
        (((-EReal.toReal (dual_based_proximal_gradient_lagrange_dual_problem_value f g A) : ℝ)) : EReal) ≤
      ((2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) /
          ((k + 1 : ℝ) ^ (2 : ℕ)) : ℝ) : EReal) :=
    shiftedDualSplitObjectiveGap_le
      (f := f)
      (g := g)
      (A := A)
      σ
      L
      h_problem
      y0
      y
      w
      htraj
      yStar
      hyStar
      k
      hk
  -- Rewrite the direct split-objective gap back to the displayed dual objective gap.
  rw [dualObjectiveGap_eq_splitObjectiveGap
    (f := f) (g := g) (A := A) σ h_problem yStar hyStar (y k)]
  exact hgap

/-- If `(u k, y k, w k, t k)` is generated by the fast dual
proximal-gradient method with constant parameter `L`, then every iterate with `1 ≤ k` satisfies
`qOpt - q (y k) ≤ 2 L ‖y0 - yStar‖^2 / (k + 1)^2` for every optimal dual point `yStar`. -/
theorem fast_dual_proximal_gradient_dual_objective_gap_le
    (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y0 : V) (u : ℕ → E) (y w : ℕ → V) (t : ℕ → ℝ)
    (htraj : IsFastDualProximalGradientPrimalTrajectory f g A σ L y0 u y w t)
    (yStar : V)
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    (k : ℕ) (hk : 1 ≤ k) :
    dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A (y k) ≤
      ((2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) /
          ((k + 1 : ℝ) ^ (2 : ℕ)) : ℝ) : EReal) := by
  simpa using
    fast_dual_proximal_gradient_dual_objective_gap_le_of_dual_trajectory
      f
      g
      A
      σ
      L
      h_problem
      y0
      y
      w
      (IsFastDualProximalGradientPrimalTrajectory.toDualTrajectory
        f
        g
        A
        h_problem
        htraj)
      yStar
      hyStar
      k
      hk

/-- Under the dual-based proximal-gradient problem hypotheses, let `y` be an accelerated dual
trajectory with constant parameter `L ≥ ‖A‖² / σ`, and let `x k` maximize
`x ↦ ⟪x, Aᵀ (y k)⟫ - f x` at each index. For any primal minimizer `xStar` of
`f + (g ∘ A)`, any attaining dual maximizer `yStar`, and any `k ≥ 1`, the squared distance
`‖x k - xStar‖²` is at most `4 L ‖y0 - yStar‖² / (σ (k + 1)²)`. -/
theorem fast_dual_proximal_gradient_primal_sqdist_le_of_dual_trajectory
    (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y0 : V) (x : ℕ → E) (y w : ℕ → V)
    (htraj : IsFastDualProximalGradientDualTrajectory A.toContinuousLinearMap σ
      (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
      (fun z : V ↦ ∇
        (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z)
      L y0 y w)
    (hx : ∀ k : ℕ, x k ∈ dual_proximal_gradient_primal_x_argmax f A (y k))
    (xStar : E)
    (hxStar : IsMinOn (f + (g ∘ A)) Set.univ xStar)
    (yStar : V)
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      4 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / ((σ : ℝ) * ((k + 1 : ℝ) ^ (2 : ℕ))) := by
  -- First control the primal squared distance by the dual gap at the same iterate.
  have hhalf_gap :
      ((((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
        dual_based_proximal_gradient_lagrange_dual_objective_primal f g A (y k) := by
    simpa using
      half_sigma_sqdist_le_dual_gap_of_primal_argmax
        (f := f)
        (g := g)
        (A := A)
        σ
        h_problem
        (y k)
        (x k)
        xStar
        (hx k)
        hxStar
  -- Then insert the accelerated `O(1 / k^2)` dual-gap estimate.
  have hgap_rate :
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
        dual_based_proximal_gradient_lagrange_dual_objective_primal f g A (y k) ≤
          ((2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / ((k + 1 : ℝ) ^ (2 : ℕ)) : ℝ) : EReal) := by
    simpa using
      fast_dual_proximal_gradient_dual_objective_gap_le_of_dual_trajectory
        (f := f)
        (g := g)
        (A := A)
        σ
        L
        h_problem
        y0
        y
        w
        htraj
        yStar
        hyStar
        k
        hk
  -- Compose the two bounds in the extended reals.
  have hbound_ereal :
      ((((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        ((2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / ((k + 1 : ℝ) ^ (2 : ℕ)) : ℝ) : EReal) :=
    le_trans hhalf_gap hgap_rate
  -- Both ends are real coercions, so the remaining work is a scalar inequality in `ℝ`.
  have hbound_real :
      ((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) ≤
        2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / ((k + 1 : ℝ) ^ (2 : ℕ)) := by
    exact EReal.coe_le_coe_iff.mp hbound_ereal
  have hσ_pos : 0 < (σ : ℝ) := σ.2
  have hden_pos : 0 < ((k + 1 : ℝ) ^ (2 : ℕ)) := by
    positivity
  -- Clear the positive denominator `(k + 1)^2`, then normalize the factor `(σ / 2)`.
  have hmul :
      (((σ : ℝ) / 2) * ‖x k - xStar‖ ^ (2 : ℕ)) * ((k + 1 : ℝ) ^ (2 : ℕ)) ≤
        2 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) := by
    exact (le_div_iff₀ hden_pos).mp hbound_real
  have hscaled :
      (σ : ℝ) * ‖x k - xStar‖ ^ (2 : ℕ) * ((k + 1 : ℝ) ^ (2 : ℕ)) ≤
        4 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) := by
    nlinarith
  have htotal_pos : 0 < (σ : ℝ) * ((k + 1 : ℝ) ^ (2 : ℕ)) :=
    mul_pos hσ_pos hden_pos
  -- Cancel the positive denominator to recover the displayed primal-distance estimate.
  exact
    (le_div_iff₀ htotal_pos).2 <| by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled

/-- Under the dual-based proximal-gradient problem hypotheses, let `(u, y, w, t)` be an
accelerated primal-form trajectory with constant parameter `L ≥ ‖A‖² / σ`. If `x k` maximizes
`x ↦ ⟪x, Aᵀ (y k)⟫ - f x` at each index, then for any primal minimizer `xStar` of
`f + (g ∘ A)`, any attaining dual maximizer `yStar`, and any `k ≥ 1`, the squared distance
`‖x k - xStar‖²` is at most `4 L ‖y0 - yStar‖² / (σ (k + 1)²)`. -/
theorem fast_dual_proximal_gradient_primal_sqdist_le
    (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y0 : V) (u x : ℕ → E) (y w : ℕ → V) (t : ℕ → ℝ)
    (htraj : IsFastDualProximalGradientPrimalTrajectory f g A σ L y0 u y w t)
    (hx : ∀ k : ℕ, x k ∈ dual_proximal_gradient_primal_x_argmax f A (y k))
    (xStar : E)
    (hxStar : IsMinOn (f + (g ∘ A)) Set.univ xStar)
    (yStar : V)
    (hyStar : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yStar =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      4 * (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / ((σ : ℝ) * ((k + 1 : ℝ) ^ (2 : ℕ))) := by
  simpa using
    fast_dual_proximal_gradient_primal_sqdist_le_of_dual_trajectory
      f g A σ L h_problem y0 x y w
      (IsFastDualProximalGradientPrimalTrajectory.toDualTrajectory
        f g A h_problem
        htraj)
      hx
      xStar hxStar yStar hyStar k hk

end
