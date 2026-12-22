/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import ReasLib.Analysis.MetricSpace.MinimizingSequence
public import ReasLib.Optimization.Algorithms.ProximalGradient.ConvexRate
import all ReasLib.Optimization.Algorithms.Internal.ObjectiveGap
import ReasLib.Optimization.Algorithms.ProximalGradient.Fejer
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Norm convergence of convex proximal gradient

In a proper real inner product space, the entire proximal-gradient
trajectory for a convex composite problem converges in norm to a
minimizer under constant curvature or least-accepted B2 backtracking.
The proofs relate these schedules to the objective-gap bound, identify
cluster points as minimizers, and handle the zero smoothness constant
through the positive backtracking seed.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section
noncomputable section
section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- Convex PG objective values converge to the minimum as a consequence of its
positive fixed-step update and the inverse-time rate. -/
theorem is_l_smooth_on.proximal_gradient_tendsto_value
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) :
    Tendsto (fun n => f (x n)+h (x n)) atTop (𝓝 (f z+h z)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ =>
      1/(2*((n : ℝ)+1)*a)*‖x 0-z‖^2) atTop (𝓝 0) := by
    convert hn.const_div_atTop (‖x 0-z‖^2/(2*a)) using 1
    funext n
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  exact objective_tendsto_of_gap_bound hz
    (fun n => hf.proximal_gradient_rate hc hh ha hstep hx n z) hlim

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

/-- Convex finite-dimensional PG converges to an actual minimizer, without a KL
assumption. Fejér monotonicity supplies boundedness; convexity supplies objective
continuity. The limit is obtained from the orbit, not supplied as a hypothesis. -/
theorem is_l_smooth_on.proximal_gradient_exists_minimizer_tendsto
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    (hmin : ∃ z, IsMinOn (f+h) univ z) :
    ∃ p, IsMinOn (f+h) univ p ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨z, hz⟩ := hmin
  have hcont : Continuous (f+h) := continuousOn_univ.mp ((hc.add hh).continuousOn isOpen_univ)
  apply exists_isMinOn_tendsto_of_fejer_of_tendsto_value hcont hz
    (hf.proximal_gradient_tendsto_value hc hh ha hstep hx hz)
  intro p hp n
  have hd := hf.proximal_gradient_step_potential hc hh ha.le (hx n) p
  have hgap : 0 ≤ f (x (n+1))+h (x (n+1))-(f p+h p) :=
    sub_nonneg.mpr (hp (mem_univ _))
  have hres : 0 ≤ (1-(L : ℝ)*a)*‖x (n+1)-x n‖^2 :=
    mul_nonneg (sub_nonneg.mpr hstep) (sq_nonneg _)
  have hsq : ‖x (n+1)-p‖^2 ≤ ‖x n-p‖^2 := by nlinarith
  simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end

section

open Set
open scoped Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
variable {x : ℕ → E} {L : ℕ → PosReal}

namespace IsConvexCompositeSmoothMinimizationProblem

/-- A proximal-gradient trajectory uses either constant curvature `L n = Lf`, or
B2 backtracking with positive seed `s` and growth factor `η`. At each iteration B2
uses the least accepted geometric trial, starting from the seed at index zero and
the previous accepted curvature at subsequent indices. -/
abbrev SourceConvergenceStepsizeRule
    {XStar : Set E} {FOpt : ℝ}
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L) : Prop :=
  uses_proximal_gradient_Lf_stepsize_rule Lf L ∨
    ∃ s : PosReal, ∃ η : ProximalGradientBacktrackingGrowthFactor,
      @uses_proximal_gradient_backtracking_B2_rule E _ _ _ f g
        hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact x L htraj s η

omit [ProperSpace E] in
/-- Enlarging the smoothness constant preserves `is_l_smooth_on` on the same set. -/
private lemma isLSmoothOn_mono
    {h : E → ℝ} {S : Set E} {L₁ L₂ : NNReal}
    (hh : is_l_smooth_on h S L₁)
    (hL : (L₁ : ℝ) ≤ (L₂ : ℝ)) :
    is_l_smooth_on h S L₂ := by
  -- Rewrite the owner predicate to the pointwise Lipschitz-gradient bound and enlarge the final
  -- coefficient.
  rw [is_l_smooth_on_iff] at hh ⊢
  refine ⟨hh.1, ?_⟩
  intro x hx y hy
  exact le_trans (hh.2 x hx y hy) (by gcongr)

omit [ProperSpace E] in
/-- The sum of the two summands in a convex composite smooth problem is lower semicontinuous. -/
private lemma compositeModelObjectiveLowerSemicontinuous
    {Lf : NNReal}
    (hprob : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    LowerSemicontinuous ((f + g)) := by
  have hf_closed : LowerSemicontinuous f := hprob.f_closed
  have hg_closed : LowerSemicontinuous g := hprob.g_closed
  have hg_ne_bot : ∀ y, g y ≠ ⊥ := hprob.g_proper.ne_bot
  have hf_ne_bot : ∀ y, f y ≠ ⊥ := hprob.f_ne_bot
  -- Lower semicontinuity is preserved under `EReal` addition because neither summand takes `⊥`.
  exact
    hf_closed.add' hg_closed fun y ↦
      EReal.continuousAt_add
        (Or.inr (hg_ne_bot y))
        (Or.inl (hf_ne_bot y))

/-- At every positive proximal-gradient iterate, the composite objective equals the
coercion of its real value. -/
private lemma proximalGradientPositiveIterateObjectiveEqCoeToReal
    {Lf : NNReal}
    [hprob : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) :
    (f + g) (x (k + 1)) =
      (((((f + g) (x (k + 1))).toReal : ℝ)) : EReal) := by
  have hxsucc :
      x (k + 1) ∈ effective_domain g :=
    proximalGradientPositiveIterate_memEffectiveDomainG (hproblem := hprob) htraj k
  -- Rewrite the positive iterate objective through its finite real representative.
  rw [add_apply_eq_coe_toReal_add_of_mem_effective_domain_g (hproblem := hprob) hxsucc,
    EReal.toReal_coe]

/-- Every positive proximal-gradient iterate has a nonnegative real objective gap. -/
private lemma proximalGradientPositiveIterateGapNonneg
    {Lf : NNReal}
    [hprob : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) :
    0 ≤ ((f + g) (x (k + 1))).toReal - FOpt := by
  have hxsucc :
      x (k + 1) ∈ effective_domain g :=
    proximalGradientPositiveIterate_memEffectiveDomainG (hproblem := hprob) htraj k
  exact sub_nonneg.mpr (toReal_ge_FOpt_of_memEffectiveDomainG (hproblem := hprob) hxsucc)

/-- The exact constant or least-accepted B2 schedule implies the constant-or-B2
stepsize rule with a quadratic upper model at every realized B2 successor. -/
lemma sourceConvergenceRule_constantOrBacktrackingB2
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceConvergenceStepsizeRule x L htraj) :
    hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj := by
  rcases hrule with hLf_rule | ⟨s, η, hB2⟩
  · exact Or.inl hLf_rule
  · refine Or.inr ?_
    refine ⟨s, η, ?_⟩
    exact
      @uses_proximal_gradient_backtracking_B2_rule_upperModel E _ _ _ f g
        hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact
        hproblem.f_ne_bot x L htraj s η hB2

/-- For positive smoothness bound `Lf`, the exact constant or least-accepted B2 schedule
satisfies the sublinear-rate rule with factor `1` in the constant case and
`max η (s / Lf)` in the B2 case. -/
lemma sourceConvergenceRule_existsSourceSublinearRateRuleOf_posLf
    (hLf : 0 < (Lf : ℝ))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceConvergenceStepsizeRule x L htraj) :
    ∃ α, hproblem.SourceSublinearRateStepsizeRule x L htraj α := by
  rcases hrule with hLf_rule | ⟨s, η, hB2⟩
  · -- The constant rule uses rate factor `α = 1`.
    exact ⟨1, Or.inl ⟨rfl, hLf_rule⟩⟩
  · -- The B2 rate factor uses the seed, growth factor, and positive smoothness bound.
    exact ⟨max (η : ℝ) ((s : ℝ) / (Lf : ℝ)), Or.inr ⟨hLf, s, η, rfl, hB2⟩⟩

/-- At zero smoothness, the exact schedule forces every realized curvature to equal
the positive B2 seed. -/
private lemma sourceConvergenceRule_zeroLf_constantStepsize
    (hLf0 : (Lf : ℝ) = 0)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceConvergenceStepsizeRule x L htraj) :
    ∃ s : PosReal, ∀ n, (L n : ℝ) = (s : ℝ) := by
  rcases hrule with hLf_rule | ⟨s, η, hB2⟩
  · -- The constant rule is impossible at zero smoothness because each curvature is positive.
    exact False.elim ((uses_proximal_gradient_Lf_stepsize_rule_lf_pos hLf_rule).ne' hLf0)
  · refine ⟨s, ?_⟩
    intro n
    rcases
        @proximal_gradient_backtracking_B2_stepsize_bounds E _ _ _ f g Lf
          hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact
          hproblem.f_ne_bot
          hproblem.f_effective_domain_convex
          hproblem.g_effective_domain_subset_interior_f_effective_domain
          hproblem.f_toReal_smooth_on_interior_effective_domain
          (x := x) (L := L) htraj
          s
          η
          hB2
          n with
      ⟨hs_lower, hL_upper⟩
    have hL_upper' : (L n : ℝ) ≤ (s : ℝ) := by
      have hL_upper_zero : (L n : ℝ) ≤ max (0 : ℝ) (s : ℝ) := by
        simpa [hLf0] using hL_upper
      rw [max_eq_right (le_of_lt (PosReal.coe_pos s))] at hL_upper_zero
      exact hL_upper_zero
    exact le_antisymm hL_upper' hs_lower

/-- Every sequential cluster point of a proximal-gradient trajectory satisfying the
sublinear-rate stepsize rule is an optimizer of the composite objective. -/
private lemma clusterPoint_mem_optimalSet_of_sourceSublinearRate
    {Lf : NNReal}
    [hprob : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
    {x : ℕ → E} {L : ℕ → PosReal} {α : ℝ} {xStar0 xBar : E}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hprob.SourceSublinearRateStepsizeRule x L htraj α)
    (hxStar0 : xStar0 ∈ XStar)
    (hxBar : MapClusterPt xBar Filter.atTop x) :
    xBar ∈ XStar := by
  obtain ⟨ψ, hψmono, hψtendsto⟩ := MapClusterPt.tendsto_subseq hxBar
  have hshift_tendsto :
      Filter.Tendsto (fun n ↦ x (ψ (n + 1))) Filter.atTop (nhds xBar) := by
    -- Shift the subsequence so the rate estimate applies at positive indices.
    exact
      hψtendsto.comp
        (Filter.tendsto_atTop_mono Nat.le_succ Filter.tendsto_id)
  let C : ℝ := α * (Lf : ℝ) * ‖x 0 - xStar0‖ ^ (2 : ℕ) / 2
  have hsubseq_gap :
      Filter.Tendsto
        (fun n ↦ ((f + g) (x (ψ (n + 1)))).toReal - FOpt)
        Filter.atTop
        (nhds 0) := by
    have hnonneg :
        ∀ n, 0 ≤ ((f + g) (x (ψ (n + 1)))).toReal - FOpt := by
      intro n
      have hψ_pos : 1 ≤ ψ (n + 1) := by
        exact le_trans (Nat.succ_le_succ (Nat.zero_le n)) (StrictMono.id_le hψmono (n + 1))
      rw [← Nat.sub_add_cancel hψ_pos]
      exact
        proximalGradientPositiveIterateGapNonneg
          (hprob := hprob)
          (htraj := htraj)
          (ψ (n + 1) - 1)
    have hupper :
        ∀ n,
          ((f + g) (x (ψ (n + 1)))).toReal - FOpt ≤
            C / (ψ (n + 1) : ℝ) := by
      intro n
      have hψ_pos : 1 ≤ ψ (n + 1) := by
        exact le_trans (Nat.succ_le_succ (Nat.zero_le n)) (StrictMono.id_le hψmono (n + 1))
      have hbound :=
        proximal_gradient_convex_objective_gap_le
          (hproblem := hprob)
          (htraj := htraj)
          (hrule := hrule)
          hxStar0
          (ψ (n + 1))
          hψ_pos
      have hobjval :
          (f + g) (x (ψ (n + 1))) =
            (((((f + g) (x (ψ (n + 1)))).toReal : ℝ)) : EReal) := by
        rw [← Nat.sub_add_cancel hψ_pos]
        exact
          proximalGradientPositiveIterateObjectiveEqCoeToReal
            (hprob := hprob)
            (htraj := htraj)
            (ψ (n + 1) - 1)
      rw [hobjval] at hbound
      exact EReal.coe_le_coe_iff.mp (by
        simpa [C, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbound)
    have hbound_tendsto :
        Filter.Tendsto (fun n ↦ C / (ψ (n + 1) : ℝ)) Filter.atTop (nhds 0) := by
      -- The shifted strictly monotone extraction still tends to infinity, so the reciprocal bound
      -- vanishes.
      exact
        (tendsto_const_div_atTop_nhds_zero_nat C).comp
          (hψmono.tendsto_atTop.comp
            (Filter.tendsto_atTop_mono Nat.le_succ Filter.tendsto_id))
    exact squeeze_zero hnonneg hupper hbound_tendsto
  have hsubseq_obj_real :
      Filter.Tendsto
        (fun n ↦ ((f + g) (x (ψ (n + 1)))).toReal)
        Filter.atTop
        (nhds FOpt) := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      hsubseq_gap.const_add FOpt
  have hsubseq_obj :
      Filter.Tendsto
        (fun n ↦ (f + g) (x (ψ (n + 1))))
        Filter.atTop
        (nhds (FOpt : EReal)) := by
    have hvals :
        (fun n ↦ (f + g) (x (ψ (n + 1)))) =
          fun n ↦ (((((f + g) (x (ψ (n + 1)))).toReal : ℝ)) : EReal) := by
      ext n
      have hψ_pos : 1 ≤ ψ (n + 1) := by
        exact le_trans (Nat.succ_le_succ (Nat.zero_le n)) (StrictMono.id_le hψmono (n + 1))
      rw [← Nat.sub_add_cancel hψ_pos]
      exact
        proximalGradientPositiveIterateObjectiveEqCoeToReal
          (hprob := hprob)
          (htraj := htraj)
          (ψ (n + 1) - 1)
    have hcoe :
        Filter.Tendsto
          (fun n ↦
            (((((f + g) (x (ψ (n + 1)))).toReal : ℝ)) : EReal))
          Filter.atTop
          (nhds (FOpt : EReal)) := by
      exact (continuous_coe_real_ereal.tendsto FOpt).comp hsubseq_obj_real
    rw [hvals]
    exact hcoe
  have hxBar_le_opt :
      (f + g) xBar ≤ (FOpt : EReal) := by
    have hxBar_le_liminf :
        (f + g) xBar ≤
          Filter.liminf (fun n ↦ (f + g) (x (ψ (n + 1)))) Filter.atTop :=
      lowerSemicontinuous_value_le_liminf_along_sequence (f + g)
        (compositeModelObjectiveLowerSemicontinuous hprob) hshift_tendsto
    rw [hsubseq_obj.liminf_eq] at hxBar_le_liminf
    exact hxBar_le_liminf
  -- Compare the cluster-point value with the global lower bound `FOpt`.
  rw [hprob.optimal_set_eq]
  refine (mem_unconstrained_problem_solutions_iff_forall_le).2 ?_
  intro z
  exact le_trans hxBar_le_opt (hprob.optimal_value_isGLB.1 ⟨z, rfl⟩)

-- Fejér monotonicity bounds the orbit in a closed ball about an optimizer.
-- Compactness gives a cluster point, and the objective-gap estimate and lower semicontinuity
-- make every cluster point optimal. Fejér monotonicity then gives full convergence.
/-- In a proper real inner product space, the whole proximal-gradient trajectory of a
convex composite smooth problem converges in norm to an optimizer under either
constant curvature `Lf` or least-accepted B2 backtracking. -/
theorem proximal_gradient_tendsto_optimal_point
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceConvergenceStepsizeRule x L htraj) :
    ∃ xStar ∈ XStar, Filter.Tendsto x Filter.atTop (nhds xStar) := by
  obtain ⟨xStar0, hxStar0⟩ := hproblem.optimal_set_nonempty
  have hFejer :
      IsFejerMonotoneWithRespectTo x XStar :=
    proximal_gradient_fejer_monotonicity
      (htraj := htraj)
      (sourceConvergenceRule_constantOrBacktrackingB2 (hproblem := hproblem) htraj hrule)
  let r : ℝ := dist (x 0) xStar0
  have hball : ∀ n : ℕ, x n ∈ Metric.closedBall xStar0 r := by
    intro n
    have hdist : dist (x n) xStar0 ≤ dist (x 0) xStar0 := by
      induction n with
      | zero =>
          exact le_rfl
      | succ n ih =>
          exact le_trans (hFejer xStar0 hxStar0 n) ih
    simpa [r, Metric.mem_closedBall] using hdist
  have hfreq :
      ∃ᶠ n in Filter.atTop, x n ∈ Metric.closedBall xStar0 r :=
    (Filter.Eventually.of_forall hball).frequently
  rcases (isCompact_closedBall xStar0 r).exists_mapClusterPt_of_frequently hfreq with
    ⟨xBar, -, hxBar⟩
  have hlimitPoints_subset :
      {y : E | MapClusterPt y Filter.atTop x} ⊆ XStar := by
    intro y hy
    by_cases hLf : 0 < (Lf : ℝ)
    · -- Positive smoothness gives a factor for the sublinear-rate estimate.
      obtain ⟨α, hsub⟩ :=
        sourceConvergenceRule_existsSourceSublinearRateRuleOf_posLf
          (hproblem := hproblem)
          hLf
          htraj
          hrule
      exact
        clusterPoint_mem_optimalSet_of_sourceSublinearRate
          (hprob := hproblem)
          (htraj := htraj)
          (hrule := hsub)
          hxStar0
          hy
    · -- At zero smoothness the curvatures equal the B2 seed, which is a positive smoothness
      -- bound for the same objective.
      have hLf0 : (Lf : ℝ) = 0 := le_antisymm (le_of_not_gt hLf) Lf.2
      obtain ⟨s, hsconst⟩ :=
        sourceConvergenceRule_zeroLf_constantStepsize
          (hproblem := hproblem)
          hLf0
          htraj
          hrule
      have hsmoothSurrogate :
          is_l_smooth_on
            (fun z ↦ (f z).toReal)
            (interior (effective_domain f))
            (PosReal.toNNReal s) := by
        have hLsurrogate : (Lf : ℝ) ≤ ((PosReal.toNNReal s : NNReal) : ℝ) := by
          simpa [hLf0, PosReal.coe_toNNReal] using (le_of_lt (PosReal.coe_pos s))
        exact
          isLSmoothOn_mono
            hproblem.f_toReal_smooth_on_interior_effective_domain
            hLsurrogate
      have hproblemSurrogate :
          IsConvexCompositeSmoothMinimizationProblem
            f
            g
            XStar
            FOpt
            (PosReal.toNNReal s) := by
        refine
          { f_ne_bot := hproblem.f_ne_bot
            g_proper := hproblem.g_proper
            f_closed := hproblem.f_closed
            g_closed := hproblem.g_closed
            f_convex := hproblem.f_convex
            g_convex := hproblem.g_convex
            g_effective_domain_subset_interior_f_effective_domain :=
              hproblem.g_effective_domain_subset_interior_f_effective_domain
            f_toReal_smooth_on_interior_effective_domain := hsmoothSurrogate
            optimal_set_eq := hproblem.optimal_set_eq
            optimal_set_nonempty := hproblem.optimal_set_nonempty
            optimal_value_isGLB := hproblem.optimal_value_isGLB }
      have hsubSurrogate :
          hproblemSurrogate.SourceSublinearRateStepsizeRule x L htraj 1 := by
        -- The zero-`Lf` branch has already collapsed the realized stepsizes to the constant seed.
        exact Or.inl ⟨rfl, fun n ↦ by simpa [PosReal.coe_toNNReal] using hsconst n⟩
      exact
        clusterPoint_mem_optimalSet_of_sourceSublinearRate
          (Lf := PosReal.toNNReal s)
          (hprob := hproblemSurrogate)
          (htraj := htraj)
          (hrule := hsubSurrogate)
          hxStar0
          hy
  have hlimitPoint : ∃ y : E, MapClusterPt y Filter.atTop x := ⟨xBar, hxBar⟩
  obtain ⟨xStar, hxStarCluster, hxTendsto⟩ :=
    tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo hFejer hlimitPoints_subset hlimitPoint
  exact ⟨xStar, hlimitPoints_subset hxStarCluster, hxTendsto⟩

end IsConvexCompositeSmoothMinimizationProblem

end
