/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.ConvexProgram.KuhnTucker
public import ReasLib.Analysis.Convex.MinimizingSequence
public import Mathlib.Topology.Semicontinuity.Basic
import ReasLib.Analysis.Convex.FunctionOn
import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Attainment in ordinary convex programs

For a Kuhn–Tucker vector, the primal infimum and the infimum of the weighted
objective agree and are finite. If the extended weighted objective is closed,
proper, and has a unique global minimizer, that minimizer is the limit of a
feasible sequence whose primal objective values are bounded above by the
optimal value plus `1 / (k + 1)`.

Lower semicontinuity of the objective and inequality constraints, together with
the affine equality constraints, turns a limit in the ambient constraint set
of such a sequence into a primal minimizer. Conversely, any primal minimizer
gives a constant sequence with the required bound. The module also gives
conditions on the program data for the extended objective to be closed and
proper and deduces unique primal optimality from its unique global minimizer.
-/

public section

open scoped BigOperators

namespace BookOrdinaryConvexProgram

/-- If `xbar` minimizes the extended weighted objective and every global minimizer
equals `xbar`, its global minimizer set is the singleton `{xbar}`. -/
private theorem minimizerSet_eq_singleton
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (xbar : Fin n → ℝ)
    (hxbar_min :
      ∀ y : Fin n → ℝ,
        P.extendedKuhnTuckerObjective lambda xbar ≤ P.extendedKuhnTuckerObjective lambda y)
    (hunique :
      ∀ y : Fin n → ℝ,
        (∀ z : Fin n → ℝ,
          P.extendedKuhnTuckerObjective lambda y ≤ P.extendedKuhnTuckerObjective lambda z) →
        y = xbar) :
    unconstrained_problem_solutions (P.extendedKuhnTuckerObjective lambda) =
      ({xbar} : Set (Fin n → ℝ)) := by
  ext y
  rw [mem_unconstrained_problem_solutions_iff_forall_le, Set.mem_singleton_iff]
  exact ⟨hunique y, fun hy => hy.symm ▸ hxbar_min⟩

/-- A feasible sequence with a reciprocal objective-error bound has extended weighted
values converging to the global infimum when the weighted and primal values agree at the
given minimizer. -/
private theorem tendsto_extendedObjective_iInf
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    {v : ℝ} (xbar : Fin n → ℝ)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i)
    (hv :
      sInf ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) =
        (v : EReal))
    (hxbarC : xbar ∈ P.constraintSet)
    (hxbar_min :
      ∀ y : Fin n → ℝ,
        P.extendedKuhnTuckerObjective lambda xbar ≤ P.extendedKuhnTuckerObjective lambda y)
    (hxbar_kuhn_eq_v :
      ((P.kuhnTuckerObjective lambda xbar : ℝ) : EReal) = (v : EReal))
    (xSeq : ℕ → (Fin n → ℝ))
    (hxSeqFeas : ∀ k : ℕ, xSeq k ∈ P.feasibleSet)
    (hxSeqNear : ∀ k : ℕ, P.objective (xSeq k) ≤ v + 1 / ((k : ℝ) + 1)) :
    Filter.Tendsto
      (fun k : ℕ => P.extendedKuhnTuckerObjective lambda (xSeq k))
      Filter.atTop
      (nhds (⨅ y, P.extendedKuhnTuckerObjective lambda y)) := by
  -- First squeeze the real Kuhn--Tucker values between `v` and the explicit upper envelope.
  have hUpperTendsto :
      Filter.Tendsto
        (fun k : ℕ => v + 1 / ((k : ℝ) + 1))
        Filter.atTop
        (nhds v) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto
          (fun k : ℕ => v + 1 / ((k : ℝ) + 1))
          Filter.atTop
          (nhds (v + 0)))
  have hLowerBound :
      ∀ k : ℕ, v ≤ P.kuhnTuckerObjective lambda (xSeq k) := by
    intro k
    have hxkC : xSeq k ∈ P.constraintSet := (hxSeqFeas k).1
    have hxk_ge :
        (v : EReal) ≤ ((P.kuhnTuckerObjective lambda (xSeq k) : ℝ) : EReal) := by
      rw [← hv]
      exact sInf_le ⟨xSeq k, hxkC, rfl⟩
    exact EReal.coe_le_coe_iff.1 hxk_ge
  have hUpperBound :
      ∀ k : ℕ, P.kuhnTuckerObjective lambda (xSeq k) ≤ v + 1 / ((k : ℝ) + 1) := by
    intro k
    exact le_trans
      (kuhnTuckerObjective_le_of_feasible
        P lambda (hxSeqFeas k) hlambda_nonneg)
      (hxSeqNear k)
  have hKuhnTendsto :
      Filter.Tendsto
        (fun k : ℕ => P.kuhnTuckerObjective lambda (xSeq k))
        Filter.atTop
        (nhds v) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun k : ℕ => P.kuhnTuckerObjective lambda (xSeq k))
      (g := fun _ : ℕ => v)
      (h := fun k : ℕ => v + 1 / ((k : ℝ) + 1))
      tendsto_const_nhds
      hUpperTendsto
      ?_
      ?_
    · intro k
      exact hLowerBound k
    · intro k
      exact hUpperBound k
  -- Then transport that real convergence through the coercion into `EReal`.
  have hcoeContinuous : Continuous fun t : ℝ => ((t : ℝ) : EReal) := by
    simpa using (EReal.continuous_coe_iff (f := fun t : ℝ => t)).2 continuous_id
  have hExtendedTendsto_v :
      Filter.Tendsto
        (fun k : ℕ => P.extendedKuhnTuckerObjective lambda (xSeq k))
        Filter.atTop
        (nhds (v : EReal)) := by
    have hKuhnERealTendsto :
        Filter.Tendsto
          (fun k : ℕ => ((P.kuhnTuckerObjective lambda (xSeq k) : ℝ) : EReal))
          Filter.atTop
          (nhds (v : EReal)) :=
      hcoeContinuous.continuousAt.tendsto.comp hKuhnTendsto
    refine Filter.Tendsto.congr' ?_ hKuhnERealTendsto
    refine Filter.Eventually.of_forall ?_
    intro k
    exact
      extendedKuhnTuckerObjective_of_mem
        P lambda (hxSeqFeas k).1 |>.symm
  -- Identify the infimum with the value at the global minimizer.
  have hInfEq : (⨅ y, P.extendedKuhnTuckerObjective lambda y) = (v : EReal) := by
    calc
      (⨅ y, P.extendedKuhnTuckerObjective lambda y) =
          P.extendedKuhnTuckerObjective lambda xbar :=
        le_antisymm (iInf_le _ xbar) (le_iInf hxbar_min)
      _ = ((P.kuhnTuckerObjective lambda xbar : ℝ) : EReal) :=
        extendedKuhnTuckerObjective_of_mem P lambda hxbarC
      _ = (v : EReal) := hxbar_kuhn_eq_v
  simpa [hInfEq] using hExtendedTendsto_v

/-- If the extended weighted objective is closed and proper with unique global
minimizer `xbar`, the common finite optimal value yields a feasible sequence converging to
`xbar` whose objective values obey the reciprocal upper error bound. -/
theorem exists_nearOptimalSequence_tendsto_minimizer
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (xbar : Fin n → ℝ) {v : ℝ}
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i)
    (hv :
      sInf ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) =
        (v : EReal))
    (hopt : P.optimalValue = (v : EReal))
    (hclosedExtended : ERealFunction.ClosedConvexFunction (P.extendedKuhnTuckerObjective lambda))
    (hproperExtended :
      ProperConvexFunctionOn
        (Set.univ : Set (Fin n → ℝ))
        (P.extendedKuhnTuckerObjective lambda))
    (hxbar_min :
      ∀ y : Fin n → ℝ,
        P.extendedKuhnTuckerObjective lambda xbar ≤ P.extendedKuhnTuckerObjective lambda y)
    (hunique :
      ∀ y : Fin n → ℝ,
        (∀ z : Fin n → ℝ,
          P.extendedKuhnTuckerObjective lambda y ≤ P.extendedKuhnTuckerObjective lambda z) →
        y = xbar) :
    ∃ xSeq : ℕ → Fin n → ℝ,
      (∀ k, xSeq k ∈ P.feasibleSet) ∧
      (∀ k, P.objective (xSeq k) ≤ v + 1 / ((k : ℝ) + 1)) ∧
      Filter.Tendsto xSeq Filter.atTop (nhds xbar) := by
  have hKT : P.IsKuhnTuckerVector lambda := ⟨hlambda_nonneg, v, hv, hopt⟩
  -- First recover the unique minimizer's finite value and the canonical near-optimal sequence.
  have hxbarC :
      xbar ∈ P.constraintSet :=
    minimizer_mem_constraintSet P lambda xbar hKT hxbar_min
  obtain ⟨xSeq, hxSeqFeas, hxSeqNear⟩ :=
    P.asOrdinaryConvexProgram.exists_nearOptimalSequence hopt
  have hconstraint_nonempty : P.constraintSet.Nonempty :=
    constraintSet_nonempty_of_kuhnTucker P lambda hKT
  have hxbar_kuhn_eq_v :
      ((P.kuhnTuckerObjective lambda xbar : ℝ) : EReal) = (v : EReal) :=
    kuhnTuckerObjective_eq_infimum_of_minimizer
      P lambda xbar hv hxbarC hxbar_min hconstraint_nonempty
  have hminimumSetSingleton :
      unconstrained_problem_solutions (P.extendedKuhnTuckerObjective lambda) =
        ({xbar} : Set (Fin n → ℝ)) :=
    minimizerSet_eq_singleton
      P lambda xbar hxbar_min hunique
  -- Then the minimizing-sequence convergence theorem sends that sequence to the unique minimizer.
  have hnearMin :
      Filter.Tendsto
        (fun k : ℕ => P.extendedKuhnTuckerObjective lambda (xSeq k))
        Filter.atTop
        (nhds (⨅ y, P.extendedKuhnTuckerObjective lambda y)) :=
    tendsto_extendedObjective_iInf
      P lambda xbar hlambda_nonneg hv hxbarC hxbar_min hxbar_kuhn_eq_v
      xSeq hxSeqFeas hxSeqNear
  have hxSeq_tendsto :
      Filter.Tendsto xSeq Filter.atTop (nhds xbar) :=
    ERealFunction.tendsto_of_tendsto_iInf_of_unique_minimizer
      (f := P.extendedKuhnTuckerObjective lambda)
      hclosedExtended hproperExtended xbar hminimumSetSingleton xSeq hnearMin
  exact ⟨xSeq, hxSeqFeas, hxSeqNear, hxSeq_tendsto⟩

/-- If the objective and inequality constraints are lower semicontinuous, a convergent
feasible sequence with a reciprocal objective-error bound yields a feasible limit attaining
the finite primal optimal value, provided the limit lies in the ambient constraint set. -/
theorem attainsOptimalValue_of_tendsto_nearOptimalSequence
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (xbar : Fin n → ℝ) {v : ℝ}
    (hobjective_closed : LowerSemicontinuous P.objective)
    (hinequality_closed : ∀ i : Fin r, LowerSemicontinuous (P.inequalityConstraint i))
    (hxbarC : xbar ∈ P.constraintSet)
    (hopt : P.optimalValue = (v : EReal))
    (xSeq : ℕ → Fin n → ℝ)
    (hxSeqFeas : ∀ k, xSeq k ∈ P.feasibleSet)
    (hxSeqNear : ∀ k, P.objective (xSeq k) ≤ v + 1 / ((k : ℝ) + 1))
    (hxSeq_tendsto : Filter.Tendsto xSeq Filter.atTop (nhds xbar)) :
    xbar ∈ P.feasibleSet ∧ ((P.objective xbar : ℝ) : EReal) = P.optimalValue := by
  -- Convergence lets the closed sublevel sets of the inequality constraints pass to the limit.
  have hineq_feasible :
      ∀ i : Fin r, P.inequalityConstraint i xbar ≤ 0 := by
    intro i
    have hclosedSublevel :
        IsClosed {x : Fin n → ℝ | P.inequalityConstraint i x ≤ 0} :=
      (hinequality_closed i).isClosed_preimage 0
    have hmem_eventually :
        ∀ᶠ k : ℕ in Filter.atTop,
          xSeq k ∈ {x : Fin n → ℝ | P.inequalityConstraint i x ≤ 0} := by
      exact Filter.Eventually.of_forall fun k => (hxSeqFeas k).2.1 i
    have hxbar_mem_sublevel :
        xbar ∈ {x : Fin n → ℝ | P.inequalityConstraint i x ≤ 0} :=
      IsClosed.mem_of_tendsto hclosedSublevel hxSeq_tendsto hmem_eventually
    exact hxbar_mem_sublevel
  -- The affine representatives of the equality constraints are continuous on all of `ℝ^n`.
  have heq_feasible :
      ∀ i : Fin (m - r), P.equalityConstraint i xbar = 0 := by
    intro i
    rcases P.equalityConstraint_affineOn i with ⟨a, ha⟩
    have ha_tendsto :
        Filter.Tendsto (fun k : ℕ => a (xSeq k)) Filter.atTop (nhds (a xbar)) := by
      exact (AffineMap.continuous_of_finiteDimensional a).continuousAt.tendsto.comp hxSeq_tendsto
    have ha_zero_tendsto :
        Filter.Tendsto (fun k : ℕ => a (xSeq k)) Filter.atTop (nhds (0 : ℝ)) := by
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      refine Filter.Eventually.of_forall ?_
      intro k
      have hxkEq : P.equalityConstraint i (xSeq k) = 0 := (hxSeqFeas k).2.2 i
      simpa [ha (hxSeqFeas k).1] using hxkEq.symm
    have haxbar_zero : a xbar = 0 := tendsto_nhds_unique ha_tendsto ha_zero_tendsto
    simpa [ha hxbarC] using haxbar_zero
  have hxbarFeasible : xbar ∈ P.feasibleSet := by
    -- The ambient constraint membership was proved earlier, and convergence supplies the rest.
    exact ⟨hxbarC, hineq_feasible, heq_feasible⟩
  -- The lower semicontinuity of `f₀` and the explicit upper envelope force `f₀(xbar) ≤ v`.
  have hxbar_objective_le_v : P.objective xbar ≤ v := by
    by_contra hnot_le
    have hv_lt_obj : v < P.objective xbar := lt_of_not_ge hnot_le
    let ε : ℝ := (P.objective xbar - v) / 2
    have hεpos : 0 < ε := by
      dsimp [ε]
      linarith
    have honeDiv_eventually :
        ∀ᶠ k : ℕ in Filter.atTop, 1 / ((k : ℝ) + 1) < ε := by
      have honeDiv_tendsto :
          Filter.Tendsto
            (fun k : ℕ => 1 / ((k : ℝ) + 1))
            Filter.atTop
            (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact (tendsto_order.1 honeDiv_tendsto).2 ε hεpos
    have hclosedSublevel : IsClosed {x : Fin n → ℝ | P.objective x ≤ v + ε} :=
      hobjective_closed.isClosed_preimage (v + ε)
    have hmem_eventually :
        ∀ᶠ k : ℕ in Filter.atTop,
          xSeq k ∈
            {x : Fin n → ℝ | P.objective x ≤ v + ε} := by
      filter_upwards [honeDiv_eventually] with k hk
      have hxkNear' := hxSeqNear k
      linarith
    have hxbar_mem_sublevel :
        xbar ∈
          {x : Fin n → ℝ | P.objective x ≤ v + ε} :=
      IsClosed.mem_of_tendsto hclosedSublevel hxSeq_tendsto hmem_eventually
    have hxbar_obj_le_vε : P.objective xbar ≤ v + ε :=
      hxbar_mem_sublevel
    have hvε_lt_obj : v + ε < P.objective xbar := by
      dsimp [ε]
      linarith
    exact (not_le_of_gt hvε_lt_obj) hxbar_obj_le_vε
  have hobj_le_opt :
      ((P.objective xbar : ℝ) : EReal) ≤ P.optimalValue := by
    calc
      ((P.objective xbar : ℝ) : EReal) ≤ (v : EReal) := EReal.coe_le_coe_iff.2 hxbar_objective_le_v
      _ = P.optimalValue := hopt.symm
  have hopt_le_obj :
      P.optimalValue ≤ ((P.objective xbar : ℝ) : EReal) := by
    rw [BookOrdinaryConvexProgram.optimalValue]
    exact sInf_le ⟨xbar, hxbarFeasible, rfl⟩
  exact ⟨hxbarFeasible, le_antisymm hobj_le_opt hopt_le_obj⟩

/-- At a feasible point attaining the finite primal optimal value, the constant sequence
is a convergent feasible sequence satisfying the reciprocal objective-error bound. -/
theorem exists_nearOptimalSequence_tendsto_of_attainment
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (xbar : Fin n → ℝ) {v : ℝ}
    (hopt : P.optimalValue = (v : EReal))
    (hxbarFeasible : xbar ∈ P.feasibleSet)
    (hxbarValue : ((P.objective xbar : ℝ) : EReal) = P.optimalValue) :
    ∃ xSeq : ℕ → Fin n → ℝ,
      (∀ k, xSeq k ∈ P.feasibleSet) ∧
      (∀ k, P.objective (xSeq k) ≤ v + 1 / ((k : ℝ) + 1)) ∧
      Filter.Tendsto xSeq Filter.atTop (nhds xbar) := by
  have hxbarObjectiveEqV :
      P.objective xbar = v := by
    -- The attained optimal value is finite, so the `EReal` equality descends to `ℝ`.
    apply EReal.coe_eq_coe_iff.1
    calc
      ((P.objective xbar : ℝ) : EReal) = P.optimalValue := hxbarValue
      _ = (v : EReal) := hopt
  refine ⟨fun _ => xbar, ?_, ?_, ?_⟩
  · -- The constant sequence stays feasible because every term is exactly `xbar`.
    intro k
    simpa using hxbarFeasible
  · -- The explicit `1 / (k + 1)` margin is positive, so equality with `v` is enough.
    intro k
    have hmargin_nonneg : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    calc
      P.objective xbar = v := hxbarObjectiveEqV
      _ ≤ v + 1 / ((k : ℝ) + 1) := by
        exact le_add_of_nonneg_right hmargin_nonneg
  · -- A constant sequence converges to its constant value.
    exact tendsto_const_nhds

/-- When the objective and inequalities are lower semicontinuous and the primal optimal
value is finite, a point in the ambient set is feasible and attains that value exactly when
it is the limit of a feasible sequence with the reciprocal objective-error bound. -/
theorem exists_nearOptimalSequence_tendsto_iff_attainment
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (xbar : Fin n → ℝ) {v : ℝ}
    (hobjective_closed : LowerSemicontinuous P.objective)
    (hinequality_closed : ∀ i : Fin r, LowerSemicontinuous (P.inequalityConstraint i))
    (hxbarC : xbar ∈ P.constraintSet)
    (hopt : P.optimalValue = (v : EReal)) :
    (∃ xSeq : ℕ → Fin n → ℝ,
        (∀ k, xSeq k ∈ P.feasibleSet) ∧
        (∀ k, P.objective (xSeq k) ≤ v + 1 / ((k : ℝ) + 1)) ∧
        Filter.Tendsto xSeq Filter.atTop (nhds xbar)) ↔
      xbar ∈ P.feasibleSet ∧ ((P.objective xbar : ℝ) : EReal) = P.optimalValue := by
  constructor
  · rintro ⟨xSeq, hxSeqFeas, hxSeqNear, hxSeq_tendsto⟩
    -- The already-proved closed-data limit argument reads feasibility and value attainment from
    -- any convergent near-optimal feasible sequence.
    exact
      attainsOptimalValue_of_tendsto_nearOptimalSequence
        P xbar hobjective_closed hinequality_closed hxbarC hopt xSeq hxSeqFeas hxSeqNear
        hxSeq_tendsto
  · intro hxbarValueAttainer
    -- Conversely, once `xbar` itself attains the optimal value, the constant sequence suffices.
    exact
      exists_nearOptimalSequence_tendsto_of_attainment
        P xbar hopt hxbarValueAttainer.1 hxbarValueAttainer.2

/-- For a Kuhn–Tucker vector, the unique global minimizer of the closed proper
extended objective is primal optimal if the objective and all constraint functions are
lower semicontinuous. -/
theorem isOptimalSolution_of_closedProper_minimizer
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (xbar : Fin n → ℝ)
    (hKT : P.IsKuhnTuckerVector lambda)
    (hobjective_closed : LowerSemicontinuous P.objective)
    (hinequality_closed : ∀ i : Fin r, LowerSemicontinuous (P.inequalityConstraint i))
    (_hequality_closed : ∀ i : Fin (m - r), LowerSemicontinuous (P.equalityConstraint i))
    (hclosedExtended : ERealFunction.ClosedConvexFunction (P.extendedKuhnTuckerObjective lambda))
    (hproperExtended :
      ProperConvexFunctionOn
        (Set.univ : Set (Fin n → ℝ))
        (P.extendedKuhnTuckerObjective lambda))
    (hxbar_min :
      ∀ y : Fin n → ℝ,
        P.extendedKuhnTuckerObjective lambda xbar ≤ P.extendedKuhnTuckerObjective lambda y)
    (hunique :
      ∀ y : Fin n → ℝ,
        (∀ z : Fin n → ℝ,
          P.extendedKuhnTuckerObjective lambda y ≤ P.extendedKuhnTuckerObjective lambda z) →
        y = xbar) :
    P.IsOptimalSolution xbar := by
  rcases hKT with ⟨hlambda_nonneg, v, hv, hopt⟩
  have hKT' : P.IsKuhnTuckerVector lambda := ⟨hlambda_nonneg, v, hv, hopt⟩
  -- Use the convergent near-optimal sequence and pass to the limit in the constraints.
  obtain ⟨xSeq, hxSeqFeas, hxSeqNear, hxSeq_tendsto⟩ :=
    exists_nearOptimalSequence_tendsto_minimizer
      P lambda xbar hlambda_nonneg hv hopt hclosedExtended hproperExtended hxbar_min hunique
  have hxbarC :
      xbar ∈ P.constraintSet :=
    minimizer_mem_constraintSet P lambda xbar hKT' hxbar_min
  obtain ⟨hxbarFeasible, hxbarValue⟩ :=
    P.attainsOptimalValue_of_tendsto_nearOptimalSequence xbar hobjective_closed
      hinequality_closed hxbarC hopt xSeq hxSeqFeas hxSeqNear hxSeq_tendsto
  exact P.isOptimalSolution_of_objective_eq_optimalValue hxbarFeasible hxbarValue

/-- If the ambient set is closed and the objective and inequality constraints are lower
semicontinuous, the weighted Kuhn–Tucker objective with nonnegative inequality multipliers
extends by positive infinity to a closed convex function. The equality terms agree on the
ambient set with continuous affine functions. -/
theorem closedConvex_extendedKuhnTuckerObjective
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i)
    (hobjective_closed : LowerSemicontinuous P.objective)
    (hinequality_closed : ∀ i : Fin r, LowerSemicontinuous (P.inequalityConstraint i))
    (hconstraint_closed : IsClosed P.constraintSet) :
    ERealFunction.ClosedConvexFunction (P.extendedKuhnTuckerObjective lambda) := by
  classical
  choose a ha using P.equalityConstraint_affineOn
  let equalityBranch : (Fin n → ℝ) → ℝ :=
    fun x => ∑ i : Fin (m - r), P.equalityMultipliers lambda i * a i x
  let finiteBranch : (Fin n → ℝ) → ℝ :=
    fun x =>
      P.objective x +
        (∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x) +
        equalityBranch x
  -- Convexity is the same `if-top` packaging used for properness of the extension.
  have hkuhn_conv :
      ConvexOn ℝ P.constraintSet (P.kuhnTuckerObjective lambda) :=
    convexOn_kuhnTuckerObjective
      P lambda hlambda_nonneg
  have hextended_conv :
      ConvexFunction (P.extendedKuhnTuckerObjective lambda) := by
    exact convexFunctionOn_univ_if_top (C := P.constraintSet) (g := P.kuhnTuckerObjective lambda)
      hkuhn_conv
  -- The weighted inequality terms remain lower semicontinuous because their coefficients are
  -- nonnegative.
  have hineq_term_lsc :
      ∀ i : Fin r,
        LowerSemicontinuous
          (fun x => P.inequalityMultipliers lambda i * P.inequalityConstraint i x) := by
    intro i
    let scale : ℝ → ℝ := fun t => P.inequalityMultipliers lambda i * t
    have hscale_cont : Continuous scale := by
      exact continuous_const.mul continuous_id
    have hscale_mon : Monotone scale := by
      intro s t hst
      dsimp [scale]
      exact mul_le_mul_of_nonneg_left hst (hlambda_nonneg i)
    exact hscale_cont.comp_lowerSemicontinuous (hinequality_closed i) hscale_mon
  have hineq_sum_lsc :
      LowerSemicontinuous
        (fun x => ∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x) := by
    exact lowerSemicontinuous_sum fun i _hi => hineq_term_lsc i
  -- On the ambient set `C`, the equality constraints agree with affine maps, so their weighted
  -- sum is continuous after replacing them by those affine representatives.
  have hequality_cont : Continuous equalityBranch := by
    dsimp [equalityBranch]
    refine continuous_finsetSum _ ?_
    intro i _hi
    exact (continuous_const.mul (AffineMap.continuous_of_finiteDimensional (a i)))
  have hfiniteBranch_lsc : LowerSemicontinuous finiteBranch := by
    dsimp [finiteBranch]
    exact hobjective_closed.add hineq_sum_lsc |>.add hequality_cont.lowerSemicontinuous
  -- Closed sublevels of the real-valued branch become closed sublevels of the extension after
  -- intersecting with the closed ambient constraint set.
  have hextended_lsc : LowerSemicontinuous (P.extendedKuhnTuckerObjective lambda) := by
    refine (lowerSemicontinuous_iff_isClosed_real_sublevelSets
      (P.extendedKuhnTuckerObjective lambda)).2 ?_
    intro α
    have hsublevel_eq :
        {x : Fin n → ℝ | P.extendedKuhnTuckerObjective lambda x ≤ (α : EReal)} =
          P.constraintSet ∩ {x : Fin n → ℝ | finiteBranch x ≤ α} := by
      ext x
      by_cases hx : x ∈ P.constraintSet
      · have heqBranch :
            equalityBranch x =
              ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x := by
          dsimp [equalityBranch]
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simp [ha i hx]
        have hfinite_eq :
            finiteBranch x = P.kuhnTuckerObjective lambda x := by
          dsimp [finiteBranch]
          simp [BookOrdinaryConvexProgram.kuhnTuckerObjective, heqBranch]
        simp [BookOrdinaryConvexProgram.extendedKuhnTuckerObjective, hx, hfinite_eq,
          EReal.coe_le_coe_iff]
      · simp [BookOrdinaryConvexProgram.extendedKuhnTuckerObjective, hx]
    change IsClosed {x | P.extendedKuhnTuckerObjective lambda x ≤ (α : EReal)}
    rw [hsublevel_eq]
    exact hconstraint_closed.inter (hfiniteBranch_lsc.isClosed_preimage α)
  exact ⟨hextended_conv, hextended_lsc⟩

/-- On a nonempty ambient set, the weighted Kuhn–Tucker objective with nonnegative
inequality multipliers extends by positive infinity to a proper convex function. -/
theorem properConvex_extendedKuhnTuckerObjective
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i)
    (hconstraint_nonempty : P.constraintSet.Nonempty) :
    ProperConvexFunctionOn
      (Set.univ : Set (Fin n → ℝ))
      (P.extendedKuhnTuckerObjective lambda) := by
  -- First package convexity of the finite branch on the ambient set `C = P.constraintSet`.
  have hkuhn_conv :
      ConvexOn ℝ P.constraintSet (P.kuhnTuckerObjective lambda) :=
    convexOn_kuhnTuckerObjective
      P lambda hlambda_nonneg
  have hextended_conv :
      ConvexFunctionOn
        (Set.univ : Set (Fin n → ℝ))
        (P.extendedKuhnTuckerObjective lambda) := by
    exact convexFunctionOn_univ_if_top (C := P.constraintSet) (g := P.kuhnTuckerObjective lambda)
      hkuhn_conv
  rcases hconstraint_nonempty with ⟨x0, hx0C⟩
  -- A point of `constraintSet` gives a finite epigraph witness for the extension.
  have hnonempty_epigraph :
      Set.Nonempty
        (epigraph
          (Set.univ : Set (Fin n → ℝ))
          (P.extendedKuhnTuckerObjective lambda)) := by
    refine ⟨(x0, P.kuhnTuckerObjective lambda x0), ?_⟩
    refine (mem_epigraph_univ_iff (f := P.extendedKuhnTuckerObjective lambda)).2 ?_
    simp [BookOrdinaryConvexProgram.extendedKuhnTuckerObjective, hx0C]
  -- The extension takes only finite real values or `⊤`, so it never reaches `⊥`.
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)),
        P.extendedKuhnTuckerObjective lambda x ≠ (⊥ : EReal) := by
    intro x _hx
    by_cases hxC : x ∈ P.constraintSet
    · simp [BookOrdinaryConvexProgram.extendedKuhnTuckerObjective, hxC]
    · simp [BookOrdinaryConvexProgram.extendedKuhnTuckerObjective, hxC]
  exact ⟨hextended_conv, hnonempty_epigraph, hnotbot⟩

/-- For a Kuhn–Tucker vector, the unique global minimizer of the extended weighted
objective is primal optimal when the ambient set is closed and the objective and all
constraints are lower semicontinuous. -/
theorem isOptimalSolution_of_closedData
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) (xbar : Fin n → ℝ)
    (hKT : P.IsKuhnTuckerVector lambda)
    (hobjective_closed : LowerSemicontinuous P.objective)
    (hinequality_closed : ∀ i : Fin r, LowerSemicontinuous (P.inequalityConstraint i))
    (hequality_closed : ∀ i : Fin (m - r), LowerSemicontinuous (P.equalityConstraint i))
    (hconstraint_closed : IsClosed P.constraintSet)
    (hxbar_min :
      ∀ y : Fin n → ℝ,
        P.extendedKuhnTuckerObjective lambda xbar ≤ P.extendedKuhnTuckerObjective lambda y)
    (hunique :
      ∀ y : Fin n → ℝ,
        (∀ z : Fin n → ℝ,
          P.extendedKuhnTuckerObjective lambda y ≤ P.extendedKuhnTuckerObjective lambda z) →
        y = xbar) :
    P.IsOptimalSolution xbar := by
  have hlambda_nonneg := hKT.1
  have hclosed := P.closedConvex_extendedKuhnTuckerObjective lambda hlambda_nonneg
    hobjective_closed hinequality_closed hconstraint_closed
  have hproper := P.properConvex_extendedKuhnTuckerObjective lambda hlambda_nonneg
    (P.constraintSet_nonempty_of_kuhnTucker lambda hKT)
  exact P.isOptimalSolution_of_closedProper_minimizer lambda xbar hKT hobjective_closed
    hinequality_closed hequality_closed hclosed hproper hxbar_min hunique

/-- For a Kuhn–Tucker vector, the unique global minimizer of the extended weighted
objective is the unique primal solution when the ambient set is closed and the objective
and all constraints are lower semicontinuous. -/
theorem uniqueOptimalSolution_of_closedData
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) (xbar : Fin n → ℝ)
    (hKT : P.IsKuhnTuckerVector lambda)
    (hobjective_closed : LowerSemicontinuous P.objective)
    (hinequality_closed : ∀ i : Fin r, LowerSemicontinuous (P.inequalityConstraint i))
    (hequality_closed : ∀ i : Fin (m - r), LowerSemicontinuous (P.equalityConstraint i))
    (hconstraint_closed : IsClosed P.constraintSet)
    (hxbar_min :
      ∀ y : Fin n → ℝ,
        P.extendedKuhnTuckerObjective lambda xbar ≤ P.extendedKuhnTuckerObjective lambda y)
    (hunique :
      ∀ y : Fin n → ℝ,
        (∀ z : Fin n → ℝ,
          P.extendedKuhnTuckerObjective lambda y ≤ P.extendedKuhnTuckerObjective lambda z) →
        y = xbar) :
    P.IsOptimalSolution xbar ∧ ∀ y, P.IsOptimalSolution y → y = xbar := by
  exact ⟨P.isOptimalSolution_of_closedData lambda xbar hKT hobjective_closed
    hinequality_closed hequality_closed hconstraint_closed hxbar_min hunique,
    P.optimalSolution_eq_of_unique_minimizer lambda xbar hKT hunique⟩

end BookOrdinaryConvexProgram
