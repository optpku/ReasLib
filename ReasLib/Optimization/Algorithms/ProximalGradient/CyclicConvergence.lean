/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Cyclic
import ReasLib.Optimization.Algorithms.ProximalGradient.BlockDescent
public import ReasLib.Optimization.Algorithms.ProximalGradient.BlockStationarity
public import ReasLib.Optimization.BestValue
import ReasLib.Optimization.Algorithms.ConditionalGradient.Convergence
import ReasLib.Analysis.Normed.Convergence
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Stationarity of cyclic block proximal gradient

A complete cycle gives sufficient decrease in terms of the squared
Euclidean norm of the tuple of block proximal-gradient residuals.
Summing the decreases shows that the residuals tend to zero and that
their best norm through cycle `k` decays at order `1 / √(k + 1)`.
Every cluster point of the outer iterates is feasible for the
block-separable penalty and stationary for the composite objective.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 11.
-/

public section

noncomputable section

universe v

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}

variable (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
variable (x0 : effective_domain (separableSum g))

/-- Every cyclic outer iterate lies in the effective domain of the block-separable regularizer. -/
private lemma cbpg_outer_iterate_mem_effective_domain
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    outer k ∈ effective_domain (separableSum g) := by
  intro outer
  -- The outer iterate is the zeroth auxiliary stage in the cyclic owner recursion.
  simpa using cbpg_auxiliary_iterate_mem_effective_domain hproblem x0 k 0 (Nat.zero_le p)

/-- Every cluster point of the cyclic outer iterates lies in the effective domain of the
block-separable regularizer. Lower semicontinuity bounds its objective by the finite initial value. -/
lemma cbpg_cluster_point_mem_effective_domain
    {xBar : (i : Fin p) → Ei i}
    (hxBar : MapClusterPt xBar Filter.atTop
      (cyclic_block_proximal_gradient_method hproblem
        (hproblem.interior_effective_domain_point x0))) :
    xBar ∈ effective_domain (separableSum g) := by
  let F := f + separableSum g
  let outer := cyclic_block_proximal_gradient_method hproblem
    (hproblem.interior_effective_domain_point x0)
  obtain ⟨ψ, hψmono, hψtendsto⟩ := MapClusterPt.tendsto_subseq hxBar
  have hF_closed : LowerSemicontinuous F := by
    -- Lower semicontinuity of `f` and `separableSum g` combines to the full objective.
    refine hproblem.f_closed.add' hproblem.separableSum_closed ?_
    intro z
    exact
      EReal.continuousAt_add
        (.inr ((separableSum_proper g (hf_proper := hproblem.block_g_proper)).ne_bot z))
        (.inl (hproblem.f_ne_bot z))
  have hanti : Antitone (fun k ↦ F (outer k)) := by
    -- The one-step monotonicity owner upgrades to an antitone objective sequence.
    refine antitone_nat_of_succ_le ?_
    intro k
    exact cbpg_objective_step_monotone hproblem x0 k
  have hxBar_obj :
      F xBar ≤ Filter.liminf (fun n ↦ F (outer (ψ n))) Filter.atTop :=
    lowerSemicontinuous_value_le_liminf_along_sequence
      F
      hF_closed
      hψtendsto
  have hliminf_le :
      Filter.liminf (fun n ↦ F (outer (ψ n))) Filter.atTop ≤ F (outer 0) := by
    rw [← Filter.liminf_const (f := (Filter.atTop : Filter ℕ)) (F (outer 0))]
    exact Filter.liminf_le_liminf
      (Filter.Eventually.of_forall fun n ↦ hanti (Nat.zero_le (ψ n)))
  have hxBar_obj_finite :
      F xBar < ⊤ := by
    -- The lower-semicontinuity bound keeps the cluster-point objective below the finite initial
    -- value.
    exact
      lt_of_le_of_lt
        (le_trans hxBar_obj hliminf_le)
        (lt_top_iff_ne_top.mpr (cbpg_objective_value_finite hproblem x0 0).1)
  have hsum_ne_top : separableSum g xBar ≠ ⊤ := by
    intro htop
    have hF_top : F xBar = ⊤ := by
      calc
        F xBar = f xBar + separableSum g xBar := rfl
        _ = f xBar + ⊤ := by rw [htop]
        _ = ⊤ := EReal.add_top_of_ne_bot (hproblem.f_ne_bot xBar)
    simp [hF_top] at hxBar_obj_finite
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hsum_ne_top)

section

variable [Nonempty (Fin p)]

/-- The real objective drop in one cyclic outer step bounds the squared ℓ² block residual
at the minimum block parameter, scaled by the decrease constant divided by the number of blocks. -/
lemma cbpg_real_sufficient_decrease_gradient_mapping
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let core := hproblem.toIsBlockProximalGradientProblem
    let Lmin := cbpg_min_block_stepsize Li
    let residual := fun n : ℕ ↦
      (WithLp.toLp 2 (fun i ↦ core.gradient_mapping Lmin i (outer n)) : PiLp 2 Ei)
    let F := f + separableSum g
    let C := cbpg_sufficient_decrease_constant Lf Li
    (C / (p : ℝ)) * ‖residual k‖ ^ (2 : ℕ) ≤
      (F (outer k)).toReal - (F (outer (k + 1))).toReal := by
  intro outer core Lmin residual F C
  -- Convert the owner-level `EReal` sufficient-decrease bound to a real inequality in one step.
  have hstep :
      ((((C / (p : ℝ)) * ‖residual k‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
        F (outer k) - F (outer (k + 1)) := by
    exact cbpg_sufficient_decrease_gradient_mapping hproblem x0 k
  have hgap : F (outer k) - F (outer (k + 1)) =
      (((F (outer k)).toReal - (F (outer (k + 1))).toReal : ℝ) : EReal) :=
    cbpg_objective_gap_eq_coe_toReal_sub hproblem x0 k
  rw [hgap] at hstep
  exact EReal.coe_le_coe_iff.mp hstep

/-- The squared running minimum of the cyclic block residual norms, multiplied by the
inclusive prefix length, is bounded by the sum of squared residual norms over that prefix. -/
lemma cbpg_best_gradient_mapping_sq_mul_prefix_length_le_sum
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let core := hproblem.toIsBlockProximalGradientProblem
    let Lmin := cbpg_min_block_stepsize Li
    let residual := fun n : ℕ ↦
      (WithLp.toLp 2 (fun i ↦ core.gradient_mapping Lmin i (outer n)) : PiLp 2 Ei)
    let best := fun n ↦ best_achieved_function_value (fun y ↦ ‖y‖) residual n
    (k + 1 : ℝ) * best k ^ (2 : ℕ) ≤
      Finset.sum (Finset.range (k + 1))
        (fun n ↦ ‖residual n‖ ^ (2 : ℕ)) := by
  intro outer core Lmin residual best
  have hbest_nonneg : 0 ≤ best k := by
    obtain ⟨n, hn⟩ :=
      best_achieved_function_value_exists_eq (fun y ↦ ‖y‖) residual k
    change 0 ≤ best_achieved_function_value (fun y ↦ ‖y‖) residual k
    rw [← hn]
    exact norm_nonneg _
  have hpointwise :
      ∀ n ∈ Finset.range (k + 1),
        best k ^ (2 : ℕ) ≤ ‖residual n‖ ^ (2 : ℕ) := by
    intro n hn
    have hbest_le :=
      best_achieved_function_value_le_objective_value
        (f := fun y ↦ ‖y‖) residual k n hn
    nlinarith [hbest_nonneg, norm_nonneg (residual n), hbest_le]
  -- Summing the pointwise lower bound across the whole prefix gives the structural estimate.
  calc
    (k + 1 : ℝ) * best k ^ (2 : ℕ) =
        Finset.sum (Finset.range (k + 1)) (fun _ ↦ best k ^ (2 : ℕ)) := by
      simp
    _ ≤ Finset.sum (Finset.range (k + 1))
          (fun n ↦ ‖residual n‖ ^ (2 : ℕ)) := by
      exact Finset.sum_le_sum hpointwise

/-- For a nonempty block family, the ℓ² tuple of cyclic block residuals at the minimum
block parameter tends to zero along the outer iterates. -/
theorem cbpg_gradient_mapping_tendsto_zero :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let core := hproblem.toIsBlockProximalGradientProblem
    let Lmin := cbpg_min_block_stepsize Li
    let residual := fun n : ℕ ↦
      (WithLp.toLp 2 (fun i ↦ core.gradient_mapping Lmin i (outer n)) : PiLp 2 Ei)
    Filter.Tendsto residual Filter.atTop (nhds 0) := by
  intro outer core Lmin residual
  let F := f + separableSum g
  let C := cbpg_sufficient_decrease_constant Lf Li
  let φ : ℕ → ℝ := fun k ↦ (F (outer k)).toReal
  have hanti : Antitone φ := by
    -- The composite objective is monotone in `EReal`, so its finite real representatives are
    -- antitone as well.
    refine antitone_nat_of_succ_le ?_
    intro k
    exact
      EReal.toReal_le_toReal
        (cbpg_objective_step_monotone hproblem x0 k)
        (cbpg_objective_value_finite hproblem x0 (k + 1)).2
        (cbpg_objective_value_finite hproblem x0 k).1
  have hbelow : BddBelow (Set.range φ) := by
    refine ⟨FOpt, ?_⟩
    intro y hy
    rcases hy with ⟨k, rfl⟩
    exact
      EReal.toReal_le_toReal
        (hproblem.optimal_value_isGLB.1 ⟨outer k, rfl⟩)
        (by simp)
        (cbpg_objective_value_finite hproblem x0 k).1
  have hgap_tendsto_zero :
      Filter.Tendsto
        (fun k ↦ (F (outer k)).toReal - (F (outer (k + 1))).toReal)
        Filter.atTop
        (nhds 0) :=
    objective_difference_tendsto_zero_of_antitone_bddBelow hanti hbelow
  have hconst_pos : 0 < C / (p : ℝ) := by
    have hC_pos : 0 < C := by
      let A : ℝ :=
        (Lf : ℝ) +
          2 * ((cbpg_max_block_stepsize Li : PosReal) : ℝ) +
            Real.sqrt
              (((cbpg_min_block_stepsize Li : PosReal) : ℝ) *
                ((cbpg_max_block_stepsize Li : PosReal) : ℝ))
      have hA_pos : 0 < A := by
        have hLf_nonneg : 0 ≤ (Lf : ℝ) := by positivity
        have hLmax_pos : 0 < ((cbpg_max_block_stepsize Li : PosReal) : ℝ) :=
          PosReal.coe_pos (cbpg_max_block_stepsize Li)
        have hsqrt_nonneg :
            0 ≤
              Real.sqrt
                (((cbpg_min_block_stepsize Li : PosReal) : ℝ) *
                  ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) :=
          Real.sqrt_nonneg _
        dsimp [A]
        linarith
      change 0 < cbpg_sufficient_decrease_constant Lf Li
      rw [cbpg_sufficient_decrease_constant_def]
      have hden_pos : 0 < 2 * A ^ (2 : ℕ) := by
        positivity
      simpa [A] using
        div_pos (PosReal.coe_pos (cbpg_min_block_stepsize Li)) hden_pos
    have hp_pos : 0 < (p : ℝ) := by
      simpa [Fintype.card_fin] using (Fintype.card_pos_iff.mpr ‹Nonempty (Fin p)›)
    exact div_pos hC_pos hp_pos
  have hscaled_tendsto_zero :
      Filter.Tendsto
        (fun k ↦ (C / (p : ℝ)) * ‖residual k‖ ^ (2 : ℕ))
        Filter.atTop
        (nhds 0) := by
    -- The scaled squared residuals are squeezed between `0` and the vanishing objective gaps.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      hgap_tendsto_zero
      ?_
      ?_
    · intro k
      exact mul_nonneg (le_of_lt hconst_pos) (sq_nonneg ‖residual k‖)
    · intro k
      exact cbpg_real_sufficient_decrease_gradient_mapping hproblem x0 k
  -- A positive coefficient in front of `‖residual k‖²` can be cancelled after taking square roots.
  exact Real.tendsto_zero_of_mul_norm_sq_le_storage
    (x := residual) (U := fun k ↦ (C / (p : ℝ)) * ‖residual k‖ ^ 2)
    hconst_pos (fun _ ↦ le_rfl) hscaled_tendsto_zero

/-- The running minimum of the cyclic ℓ² block residual norms over indices 0 through k
is bounded by the square root of the initial objective gap times the number of blocks, divided
by the square root of the sufficient-decrease constant times the prefix length. -/
theorem cbpg_best_gradient_mapping_norm_le_rate
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let core := hproblem.toIsBlockProximalGradientProblem
    let Lmin := cbpg_min_block_stepsize Li
    let residual := fun n : ℕ ↦
      (WithLp.toLp 2 (fun i ↦ core.gradient_mapping Lmin i (outer n)) : PiLp 2 Ei)
    let best := fun n ↦ best_achieved_function_value (fun y ↦ ‖y‖) residual n
    let F := f + separableSum g
    let C := cbpg_sufficient_decrease_constant Lf Li
    best k ≤
      Real.sqrt ((p : ℝ) * ((F x0).toReal - FOpt)) /
        Real.sqrt (C * (k + 1 : ℝ)) := by
  intro outer core Lmin residual best F C
  have hC_pos : 0 < C := by
    let A : ℝ :=
      (Lf : ℝ) +
        2 * ((cbpg_max_block_stepsize Li : PosReal) : ℝ) +
          Real.sqrt
            (((cbpg_min_block_stepsize Li : PosReal) : ℝ) *
              ((cbpg_max_block_stepsize Li : PosReal) : ℝ))
    have hA_pos : 0 < A := by
      have hLf_nonneg : 0 ≤ (Lf : ℝ) := by positivity
      have hLmax_pos : 0 < ((cbpg_max_block_stepsize Li : PosReal) : ℝ) :=
        PosReal.coe_pos (cbpg_max_block_stepsize Li)
      have hsqrt_nonneg :
          0 ≤
            Real.sqrt
              (((cbpg_min_block_stepsize Li : PosReal) : ℝ) *
                ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) :=
        Real.sqrt_nonneg _
      dsimp [A]
      linarith
    change 0 < cbpg_sufficient_decrease_constant Lf Li
    rw [cbpg_sufficient_decrease_constant_def]
    have hden_pos : 0 < 2 * A ^ (2 : ℕ) := by
      positivity
    simpa [A] using
      div_pos (PosReal.coe_pos (cbpg_min_block_stepsize Li)) hden_pos
  have hp_pos : 0 < (p : ℝ) := by
    simpa [Fintype.card_fin] using (Fintype.card_pos_iff.mpr ‹Nonempty (Fin p)›)
  have hsum_decrease :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ (C / (p : ℝ)) * ‖residual n‖ ^ (2 : ℕ)) ≤
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ (F (outer n)).toReal - (F (outer (n + 1))).toReal) := by
    -- Sum the real sufficient-decrease estimate over the whole prefix.
    refine Finset.sum_le_sum ?_
    intro n hn
    exact cbpg_real_sufficient_decrease_gradient_mapping hproblem x0 n
  have htail_ge :
      FOpt ≤ (F (outer (k + 1))).toReal := by
    exact
      EReal.toReal_le_toReal
        (hproblem.optimal_value_isGLB.1 ⟨outer (k + 1), rfl⟩)
        (by simp)
        (cbpg_objective_value_finite hproblem x0 (k + 1)).1
  have hprefix_best :
      (C / (p : ℝ)) * ((k + 1 : ℝ) * best k ^ (2 : ℕ)) ≤
        (F (outer 0)).toReal - FOpt := by
    have hprefix_best_to_tail :
        (C / (p : ℝ)) * ((k + 1 : ℝ) * best k ^ (2 : ℕ)) ≤
          (F (outer 0)).toReal - (F (outer (k + 1))).toReal := by
      -- Combine the running-best bound with the telescoping sufficient-decrease sum.
      calc
        (C / (p : ℝ)) * ((k + 1 : ℝ) * best k ^ (2 : ℕ)) ≤
            (C / (p : ℝ)) *
              Finset.sum (Finset.range (k + 1))
                (fun n ↦ ‖residual n‖ ^ (2 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left
            (cbpg_best_gradient_mapping_sq_mul_prefix_length_le_sum hproblem x0 k)
            (le_of_lt (div_pos hC_pos hp_pos))
        _ = Finset.sum (Finset.range (k + 1))
              (fun n ↦ (C / (p : ℝ)) * ‖residual n‖ ^ (2 : ℕ)) := by
          rw [Finset.mul_sum]
        _ ≤ Finset.sum (Finset.range (k + 1))
              (fun n ↦ (F (outer n)).toReal - (F (outer (n + 1))).toReal) := hsum_decrease
        _ = (F (outer 0)).toReal - (F (outer (k + 1))).toReal := by
          simpa using Finset.sum_range_sub'
            (fun n ↦ (F (outer n)).toReal) (k + 1)
    nlinarith
  -- The outer iterate at index zero is definitionally the initial point.
  have hsq_gap :
      C * ((k + 1 : ℝ) * best k ^ (2 : ℕ)) ≤
        (p : ℝ) * ((F x0).toReal - FOpt) := by
    -- Multiply the prefix estimate by `p` to match the textbook numerator and denominator.
    calc
      C * ((k + 1 : ℝ) * best k ^ (2 : ℕ)) =
          (p : ℝ) * ((C / (p : ℝ)) * ((k + 1 : ℝ) * best k ^ (2 : ℕ))) := by
        field_simp [hp_pos.ne']
      _ ≤ (p : ℝ) * ((F x0).toReal - FOpt) := by
        exact mul_le_mul_of_nonneg_left hprefix_best (le_of_lt hp_pos)
  have hbest_nonneg : 0 ≤ best k := by
    obtain ⟨n, hn⟩ :=
      best_achieved_function_value_exists_eq (fun y ↦ ‖y‖) residual k
    change 0 ≤ best_achieved_function_value (fun y ↦ ‖y‖) residual k
    rw [← hn]
    exact norm_nonneg _
  have hgap_nonneg : 0 ≤ (p : ℝ) * ((F x0).toReal - FOpt) := by
    have hbase_nonneg : 0 ≤ (F x0).toReal - FOpt := by
      exact sub_nonneg.mpr <|
        EReal.toReal_le_toReal
          (hproblem.optimal_value_isGLB.1 ⟨outer 0, rfl⟩)
          (by simp)
          (cbpg_objective_value_finite hproblem x0 0).1
    exact mul_nonneg (le_of_lt hp_pos) hbase_nonneg
  have hden_pos : 0 < C * (k + 1 : ℝ) := by
    exact mul_pos hC_pos (by positivity)
  -- Isolate the squared estimate first, then take square roots in one step.
  rw [le_div_iff₀ (Real.sqrt_pos.2 hden_pos)]
  have hsqrt_den_sq :
      Real.sqrt (C * (k + 1 : ℝ)) ^ (2 : ℕ) = C * (k + 1 : ℝ) := by
    simpa [pow_two] using Real.sq_sqrt (le_of_lt hden_pos)
  have hsqrt_gap_sq :
      Real.sqrt ((p : ℝ) * ((F x0).toReal - FOpt)) ^ (2 : ℕ) =
        (p : ℝ) * ((F x0).toReal - FOpt) := by
    simpa [pow_two] using Real.sq_sqrt hgap_nonneg
  have hsq :
      (best k * Real.sqrt (C * (k + 1 : ℝ))) ^ (2 : ℕ) ≤
        Real.sqrt ((p : ℝ) * ((F x0).toReal - FOpt)) ^ (2 : ℕ) := by
    -- Squaring both sides reduces the claimed rate to the already established prefix inequality.
    nlinarith [hsq_gap, hsqrt_den_sq, hsqrt_gap_sq]
  have hleft_nonneg : 0 ≤ best k * Real.sqrt (C * (k + 1 : ℝ)) := by
    exact mul_nonneg hbest_nonneg (Real.sqrt_nonneg _)
  have hright_nonneg : 0 ≤ Real.sqrt ((p : ℝ) * ((F x0).toReal - FOpt)) := by
    exact Real.sqrt_nonneg _
  -- Nonnegativity lets the squared comparison recover the displayed rate bound.
  nlinarith [hsq, hleft_nonneg, hright_nonneg]

/-- Along a strictly increasing subsequence of the cyclic outer iterates, the block
residuals at the minimum block parameter tend to zero in each coordinate. -/
lemma coordinate_residual_tendsto_zero_of_pilp_residual_tendsto_zero
    {ψ : ℕ → ℕ}
    (hψmono : StrictMono ψ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let core := hproblem.toIsBlockProximalGradientProblem
    let Lmin := cbpg_min_block_stepsize Li
    ∀ i : Fin p,
      Filter.Tendsto
        (fun n ↦ core.gradient_mapping Lmin i (outer (ψ n)))
        Filter.atTop
        (nhds 0) := by
  intro outer core Lmin i
  have hsubseq :
      Filter.Tendsto
        (fun n ↦ (WithLp.toLp 2 (fun j ↦ core.gradient_mapping Lmin j (outer (ψ n))) :
          PiLp 2 Ei))
        Filter.atTop (nhds 0) :=
    (cbpg_gradient_mapping_tendsto_zero hproblem x0).comp hψmono.tendsto_atTop
  have hcoord : Continuous (fun y : PiLp 2 Ei ↦ y i) := PiLp.continuous_apply 2 Ei i
  exact (hcoord.continuousAt (x := 0)).tendsto.comp hsubseq

/-- Every block residual at the minimum block parameter vanishes at each cluster point
of the cyclic outer iterates. -/
lemma cbpg_cluster_limit_block_residual_eq_zero
    {xBar : (i : Fin p) → Ei i}
    (hxBar : MapClusterPt xBar Filter.atTop
      (cyclic_block_proximal_gradient_method hproblem
        (hproblem.interior_effective_domain_point x0))) :
    let core := hproblem.toIsBlockProximalGradientProblem
    let Lmin := cbpg_min_block_stepsize Li
    ∀ i : Fin p, core.gradient_mapping Lmin i xBar = 0 := by
  intro core Lmin
  let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
  let outer := cyclic_block_proximal_gradient_method hproblem
    (hproblem.interior_effective_domain_point x0)
  obtain ⟨ψ, hψmono, hψtendsto⟩ := MapClusterPt.tendsto_subseq hxBar
  have hxBar_g :
      xBar ∈ effective_domain (separableSum g) :=
    cbpg_cluster_point_mem_effective_domain (hproblem := hproblem) (x0 := x0) hxBar
  have hxBar_int :
      xBar ∈ interior (effective_domain f) :=
    IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
      core
      hxBar_g
  have hcoord_zero :
      ∀ i : Fin p,
        Filter.Tendsto
          (fun n ↦ core.gradient_mapping Lmin i (outer (ψ n)))
          Filter.atTop
          (nhds 0) :=
    coordinate_residual_tendsto_zero_of_pilp_residual_tendsto_zero
      (hproblem := hproblem)
      (x0 := x0)
      hψmono
  have htoPiLp_tendsto :
      Filter.Tendsto (fun n ↦ toPiLp (outer (ψ n))) Filter.atTop (nhds (toPiLp xBar)) := by
    -- The cluster subsequence converges in the transported `PiLp` ambient model as well.
    exact
      ((ContinuousLinearEquiv.symm
          (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)).continuous.continuousAt.tendsto).comp
        hψtendsto
  intro i
  have hxpsi_int :
      ∀ n : ℕ, outer (ψ n) ∈ interior (effective_domain f) := by
    intro n
    exact
      IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
        core
        (cbpg_outer_iterate_mem_effective_domain (hproblem := hproblem) (x0 := x0) (ψ n))
  have hdrift_tendsto_zero :
      Filter.Tendsto
        (fun n ↦
          ((((2 : ℝ) * (Lmin : ℝ)) + (Lf : ℝ)) *
            ‖toPiLp xBar - toPiLp (outer (ψ n))‖))
        Filter.atTop
        (nhds 0) := by
    have hdiff_tendsto_zero :
        Filter.Tendsto
          (fun n ↦ toPiLp xBar - toPiLp (outer (ψ n)))
          Filter.atTop
          (nhds 0) := by
      have hdiff :
          Filter.Tendsto
            (fun n ↦ toPiLp xBar - toPiLp (outer (ψ n)))
            Filter.atTop
            (nhds (toPiLp xBar - toPiLp xBar)) := by
        exact tendsto_const_nhds.sub htoPiLp_tendsto
      simpa using hdiff
    have hnorm_tendsto_zero :
        Filter.Tendsto
          (fun n ↦ ‖toPiLp xBar - toPiLp (outer (ψ n))‖)
          Filter.atTop
          (nhds 0) := by
      simpa using hdiff_tendsto_zero.norm
    -- The continuity term vanishes because the cluster subsequence converges to `xBar`.
    simpa using hnorm_tendsto_zero.const_mul ((((2 : ℝ) * (Lmin : ℝ)) + (Lf : ℝ)))
  have hcoord_norm_tendsto_zero :
      Filter.Tendsto
        (fun n ↦ ‖core.gradient_mapping Lmin i (outer (ψ n))‖)
        Filter.atTop
        (nhds 0) := by
    -- The block residual itself tends to `0`, so its norm does as well.
    simpa using (hcoord_zero i).norm
  have hrhs_tendsto_zero :
      Filter.Tendsto
        (fun n ↦
          ((((2 : ℝ) * (Lmin : ℝ)) + (Lf : ℝ)) *
            ‖toPiLp xBar - toPiLp (outer (ψ n))‖) +
            ‖core.gradient_mapping Lmin i (outer (ψ n))‖)
        Filter.atTop
        (nhds 0) := by
    simpa using hdrift_tendsto_zero.add hcoord_norm_tendsto_zero
  have hconst_tendsto_zero :
      Filter.Tendsto (fun _ : ℕ ↦ ‖core.gradient_mapping Lmin i xBar‖) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      hrhs_tendsto_zero
      ?_
      ?_
    · intro n
      exact norm_nonneg _
    · intro n
      have hdist :
          ‖core.gradient_mapping Lmin i xBar - core.gradient_mapping Lmin i (outer (ψ n))‖ ≤
            ((((2 : ℝ) * (Lmin : ℝ)) + (Lf : ℝ)) *
              ‖toPiLp xBar - toPiLp (outer (ψ n))‖) := by
        exact cbpg_partial_gradient_mapping_difference_le_textbook_rhs
          hproblem Lmin i hxBar_int (hxpsi_int n)
      have htriangle :
          ‖core.gradient_mapping Lmin i xBar‖ ≤
            ‖core.gradient_mapping Lmin i xBar - core.gradient_mapping Lmin i (outer (ψ n))‖ +
              ‖core.gradient_mapping Lmin i (outer (ψ n))‖ := by
        -- Rewrite the residual at `xBar` as the sum of a drift term and the subsequence residual.
        simpa [sub_eq_add_neg, add_assoc] using
          (norm_add_le
            (core.gradient_mapping Lmin i xBar - core.gradient_mapping Lmin i (outer (ψ n)))
            (core.gradient_mapping Lmin i (outer (ψ n))))
      exact htriangle.trans <| by
        simpa [add_assoc, add_comm, add_left_comm] using
          add_le_add_right hdist ‖core.gradient_mapping Lmin i (outer (ψ n))‖
  have hnorm_zero :
      ‖core.gradient_mapping Lmin i xBar‖ = 0 := by
    exact tendsto_nhds_unique tendsto_const_nhds hconst_tendsto_zero
  exact norm_eq_zero.mp hnorm_zero

variable [FiniteDimensional ℝ ((i : Fin p) → Ei i)]

/-- A feasible point with all block residuals zero at the minimum block parameter is
stationary for the composite problem in the transported ℓ² geometry. -/
lemma cbpg_block_residual_zero_implies_stationary
    {x : (i : Fin p) → Ei i}
    (hx : x ∈ effective_domain (separableSum g))
    (hzero : ∀ i : Fin p,
      hproblem.toIsBlockProximalGradientProblem.gradient_mapping (cbpg_min_block_stepsize Li) i x = 0) :
    @is_stationary_point
      ((i : Fin p) → Ei i)
      (rawTupleNormedAddCommGroup (ι := Fin p) (Ei := Ei))
      (rawTupleInnerProductSpace (ι := Fin p) (Ei := Ei))
      (rawTupleFiniteDimensional (ι := Fin p) (Ei := Ei))
      f
      (separableSum g)
      x := by
  let core := hproblem.toIsBlockProximalGradientProblem
  let Lmin := cbpg_min_block_stepsize Li
  -- Zero block residuals give the subgradient conditions in the coordinatewise criterion.
  exact
    (BlockStationarity.iff_coordinatewise
      (f := f)
      (g := g)
      (block_gradient := block_gradient)
      hproblem.f_proper
      hproblem.block_g_proper
      hproblem.block_g_closed
      hproblem.block_g_convex
      hproblem.f_closed
      hproblem.f_effective_domain_convex
      hproblem.g_effective_domain_subset_interior_f_effective_domain
      hproblem.f_toReal_differentiableOn_interior_effective_domain
      hproblem.block_partial_gradient_spec
      x).2
      (fun i ↦
        (BlockStationarity.residual_eq_zero_iff
          core
          Lmin
          x
          i).1
          (hzero i))

/-- Every cluster point of the cyclic outer iterates is stationary for the sum of the
smooth term f and the block-separable regularizer in the transported ℓ² geometry. -/
theorem cbpg_cluster_point_is_stationary
    {xBar : (i : Fin p) → Ei i}
    (hxBar : MapClusterPt xBar Filter.atTop
      (cyclic_block_proximal_gradient_method hproblem
        (hproblem.interior_effective_domain_point x0))) :
    @is_stationary_point
      ((i : Fin p) → Ei i)
      (rawTupleNormedAddCommGroup (ι := Fin p) (Ei := Ei))
      (rawTupleInnerProductSpace (ι := Fin p) (Ei := Ei))
      (rawTupleFiniteDimensional (ι := Fin p) (Ei := Ei))
      f
      (separableSum g)
      xBar := by
  let core := hproblem.toIsBlockProximalGradientProblem
  let Lmin := cbpg_min_block_stepsize Li
  have hxBar_g :
      xBar ∈ effective_domain (separableSum g) :=
    cbpg_cluster_point_mem_effective_domain (hproblem := hproblem) (x0 := x0) hxBar
  have hzero :
      ∀ i : Fin p, core.gradient_mapping Lmin i xBar = 0 :=
    cbpg_cluster_limit_block_residual_eq_zero (hproblem := hproblem) (x0 := x0) hxBar
  -- The cluster-point residual vanishes blockwise, so the canonical stationary-point criterion
  -- closes the argument.
  exact
    cbpg_block_residual_zero_implies_stationary
      (hproblem := hproblem)
      hxBar_g
      hzero

end

end
