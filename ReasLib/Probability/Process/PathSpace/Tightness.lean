/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathSpace.Borel
public import ReasLib.Probability.Process.PathSpace.Oscillation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import ReasLib.MeasureTheory.Measure.ProbabilityTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
public import ReasLib.Probability.Process.PathSpace.WeakConvergence
import all ReasLib.Topology.ContinuousMap.ArzelaAscoli

/-!
# Tightness and weak compactness of continuous path laws

A family of continuous path laws has compact weak closure exactly
when the time-zero laws are tight and the probabilities of large
oscillations on each compact time interval become uniformly small
as the mesh shrinks. The proof uses Arzelà–Ascoli to obtain compact
sets of paths and Prokhorov's theorem to obtain compactness of laws.

For a sequence of path laws, tightness together with weak convergence
of every finite-dimensional marginal to its counterpart under a
given law is equivalent to weak convergence to that law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open ContinuousMap hiding compactIntervalOscillation compactIntervalOscillation_le_of_forall
open scoped ENNReal NNReal Topology

noncomputable section

universe u

open scoped BrownianPathSpace

/-- Tightness of the time-zero pushforwards of a family of continuous path laws. -/
@[expose] def initial_value_laws_tight {ι : Type u}
    (P : ι → ProbabilityMeasure BrownianPathSpace) : Prop :=
  IsTightMeasureSet (Set.range fun i ↦
    (((P i).map (fun ω ↦ ω 0) : ProbabilityMeasure ℝ) : Measure ℝ))

/-- The initial-value laws are tight iff for each positive error `ε` there is a positive
`K` such that `P_i {|ω(0)| > K} ≤ ε` for every `i`. -/
-- Proof sketch: apply the characterization of `IsTightMeasureSet` by compact sets to the family
-- of pushforwards on `ℝ`, replace compact sets by large closed intervals `[-K, K]`, and then use
-- `ProbabilityMeasure.map_apply'` for evaluation at `0` to rewrite the complements as the events
-- `{ω | K < |ω 0|}`.
theorem BrownianPathSpace.initial_value_laws_tight_iff {ι : Type u}
    (P : ι → ProbabilityMeasure BrownianPathSpace) :
    initial_value_laws_tight P ↔
      ∀ ε : NNReal, 0 < ε → ∃ K : NNReal, 0 < K ∧ ∀ i, P i {ω | K < |ω 0|} ≤ ε := by
  let evalZero : BrownianPathSpace → ℝ := fun ω ↦ ω 0
  have hEvalMeas (i : ι) : AEMeasurable evalZero (P i) :=
    (continuous_eval_const (0 : NNReal)).measurable.aemeasurable
  have hTailMeas (K : NNReal) : MeasurableSet {x : ℝ | K < |x|} := by
    exact measurableSet_Ioi.preimage continuous_abs.measurable
  constructor
  · intro hTight
    rw [initial_value_laws_tight,
      MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTight
    intro ε hε
    obtain ⟨A, hACompact, hACompl⟩ := hTight (ε : ℝ≥0∞) (by exact_mod_cast hε)
    -- Enlarge the compact witness to a closed ball centered at `0`.
    obtain ⟨R, hR⟩ := hACompact.isBounded.subset_closedBall (0 : ℝ)
    let K : NNReal := ⟨max R 1, by positivity⟩
    refine ⟨K, show 0 < K by
      change (0 : ℝ) < max R 1
      positivity, ?_⟩
    intro i
    have hA_sub_ball : A ⊆ Metric.closedBall (0 : ℝ) K := by
      intro x hx
      have hxR : x ∈ Metric.closedBall (0 : ℝ) R := hR hx
      simp [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] at hxR ⊢
      exact le_trans hxR (le_max_left _ _)
    have hTail_sub_compl : {x : ℝ | K < |x|} ⊆ Aᶜ := by
      intro x hx
      rw [Set.mem_compl_iff]
      intro hxA
      have hxBall : x ∈ Metric.closedBall (0 : ℝ) K := hA_sub_ball hxA
      have hxNotBall : x ∉ Metric.closedBall (0 : ℝ) K := by
        simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, not_le] using hx
      exact hxNotBall hxBall
    -- Rewrite the pushforward tail event back to the path-space event at time `0`.
    have hTailBound :
        (((P i).map evalZero : ProbabilityMeasure ℝ) : Measure ℝ) {x : ℝ | K < |x|}
          ≤ (ε : ℝ≥0∞) := calc
            (((P i).map evalZero : ProbabilityMeasure ℝ) : Measure ℝ) {x : ℝ | K < |x|}
                ≤ (((P i).map evalZero : ProbabilityMeasure ℝ) : Measure ℝ) Aᶜ := by
                    exact measure_mono hTail_sub_compl
            _ ≤ (ε : ℝ≥0∞) := hACompl _ ⟨i, rfl⟩
    apply ENNReal.coe_le_coe.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ((P i).map_apply' (hEvalMeas i) (hTailMeas K)).symm.trans_le hTailBound
  · intro hTail
    rw [initial_value_laws_tight,
      MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεTop : ε = ∞
    · refine ⟨∅, isCompact_empty, ?_⟩
      intro μ hμ
      simp [hεTop]
    · lift ε to NNReal using hεTop with ε'
      have hε' : 0 < ε' := by exact_mod_cast hε
      obtain ⟨K, hKPos, hKTail⟩ := hTail ε' hε'
      refine ⟨Metric.closedBall (0 : ℝ) K, isCompact_closedBall (0 : ℝ) K, ?_⟩
      intro μ hμ
      rcases hμ with ⟨i, rfl⟩
      -- The complement of the closed ball is exactly the textbook tail event.
      have hSet :
          (Metric.closedBall (0 : ℝ) K)ᶜ = {x : ℝ | K < |x|} := by
        ext x
        simp [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, not_le]
      have hBallCompl :
          (((P i).map evalZero : ProbabilityMeasure ℝ) : Measure ℝ)
              (Metric.closedBall (0 : ℝ) K)ᶜ =
            (P i {ω | K < |ω 0|} : ℝ≥0∞) := by
        rw [hSet, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        exact (P i).map_apply' (hEvalMeas i) (hTailMeas K)
      rw [hBallCompl]
      exact ENNReal.coe_le_coe.mpr (hKTail i)

/-- Uniform smallness of oscillation exceedance probabilities on each interval `[0, N]`
at a sufficiently small positive mesh, for each positive threshold and error. -/
@[expose] def uniformly_small_compact_interval_path_oscillation_probabilities {ι : Type u}
    (P : ι → ProbabilityMeasure BrownianPathSpace) : Prop :=
  ∀ η ε : NNReal, 0 < η → 0 < ε → ∀ N : ℕ,
    ∃ δ : NNReal, 0 < δ ∧
      ∀ i, P i {ω | η < compactIntervalOscillation N ω δ} ≤ ε

/-- The set of paths with initial absolute value at most `K0` and oscillation at most
`(1 / 2)^k` on each `[0, N]` at mesh `δ N k`. -/
private def BrownianPathSpace.dyadicControlSet (K0 : NNReal) (δ : ℕ → ℕ → NNReal) : Set BrownianPathSpace :=
  {ω | |ω 0| ≤ K0 ∧ ∀ N k, compactIntervalOscillation N ω (δ N k) ≤ ((1 / 2 : NNReal) ^ k)}

/-- A compact set of paths has uniformly bounded values at time `0`. -/
private lemma BrownianPathSpace.exists_evalZero_bound (K : Set BrownianPathSpace) (hK : IsCompact K) :
    ∃ K0 : NNReal, 0 < K0 ∧ ∀ ω ∈ K, |ω 0| ≤ K0 := by
  -- Proof comment: evaluate the compact family at time `0` and bound the compact image in `ℝ`
  -- by a positive closed ball centered at `0`.
  have hImageCompact : IsCompact ((fun ω : BrownianPathSpace ↦ ω 0) '' K) := by
    simpa using hK.image (continuous_eval_const (0 : NNReal))
  obtain ⟨R, hRPos, hR⟩ := hImageCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  refine ⟨⟨R, hRPos.le⟩, hRPos, ?_⟩
  intro ω hω
  have hωImage : ω 0 ∈ Metric.closedBall (0 : ℝ) R := by
    exact hR ⟨ω, hω, rfl⟩
  change |ω 0| ≤ R
  simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hωImage

/-- Bounded time-zero evaluations plus uniform equicontinuity on
`[0, N]` imply bounded evaluations at each fixed `t ∈ [0, N]`. -/
private lemma BrownianPathSpace.bounded_eval_of_equicontinuous
    (A : Set BrownianPathSpace) (N : ℕ)
    (h0 : Bornology.IsBounded ((fun ω : BrownianPathSpace ↦ ω 0) '' A))
    (hEq : UniformEquicontinuousOn ((↑) : A → NNReal → ℝ) (Set.Icc (0 : NNReal) N))
    {t : NNReal} (ht : t ∈ Set.Icc (0 : NNReal) N) :
    Bornology.IsBounded ((fun ω : BrownianPathSpace ↦ ω t) '' A) := by
  obtain ⟨R, hR⟩ := h0.subset_closedBall (0 : ℝ)
  have hEqMetric := hEq
  rw [← uniformEquicontinuous_restrict_iff ((↑) : A → NNReal → ℝ)] at hEqMetric
  rw [Metric.uniformEquicontinuous_iff] at hEqMetric
  obtain ⟨δ₀, hδ₀Pos, hδ₀Small⟩ := hEqMetric 1 zero_lt_one
  let δ : NNReal := ⟨δ₀ / 2, by positivity⟩
  have hδPos : 0 < δ := by
    change 0 < δ₀ / 2
    positivity
  have hδLt : (δ : ℝ) < δ₀ := by
    change δ₀ / 2 < δ₀
    nlinarith
  rcases NNReal.exists_subdivisionChain_zero_to N t δ ht hδPos with ⟨m, u, hu0, hum, huStep⟩
  -- Proof comment: a single time-zero bound and the common mesh bound telescope along the
  -- subdivision chain to control every `ω t`.
  have hImageSubset : ((fun ω : BrownianPathSpace ↦ ω t) '' A) ⊆ Metric.closedBall (0 : ℝ) (R + m) := by
    rintro y ⟨ω, hω, rfl⟩
    have hω0Ball : ω 0 ∈ Metric.closedBall (0 : ℝ) R := hR ⟨ω, hω, rfl⟩
    have hωBound : ∀ n ≤ m, |ω (u n)| ≤ R + n := by
      intro n hn
      induction n with
      | zero =>
          -- Proof comment: the first subdivision node is exactly `0`, so the given time-zero bound
          -- already controls the base case.
          simpa [hu0, Metric.mem_closedBall, Real.dist_eq] using hω0Ball
      | succ n ih =>
          have hnle : n ≤ m := Nat.le_of_succ_le hn
          have hprev : |ω (u n)| ≤ R + n := ih hnle
          have hmesh : dist (u n : NNReal) (u (n + 1) : NNReal) < δ :=
            huStep n (Nat.lt_of_succ_le hn)
          have hinc : |ω (u (n + 1)) - ω (u n)| < 1 := by
            have hdist := hδ₀Small (u n) (u (n + 1)) (lt_trans hmesh hδLt) ⟨ω, hω⟩
            simpa [Real.dist_eq, abs_sub_comm] using hdist
          have hsplit : ω (u (n + 1)) = (ω (u (n + 1)) - ω (u n)) + ω (u n) := by
            ring
          rw [hsplit]
          calc
            |(ω (u (n + 1)) - ω (u n)) + ω (u n)| ≤
                |ω (u (n + 1)) - ω (u n)| + |ω (u n)| := abs_add_le _ _
            _ ≤ 1 + (R + n) := by linarith
            _ = R + ↑n + 1 := by ring
            _ = R + ↑(n + 1) := by
              simp [Nat.cast_add, add_assoc]
    have hωt : |ω t| ≤ R + m := by
      simpa [hum] using hωBound m le_rfl
    simpa [Metric.mem_closedBall, Real.dist_eq] using hωt
  exact Metric.isBounded_closedBall.subset hImageSubset

/-- Compact convergence embeds `BrownianPathSpace` as a closed subset of the
ambient `UniformOnFun` space. -/
private lemma BrownianPathSpace.isClosedEmbedding_toUniformOnFun :
    Topology.IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set NNReal | IsCompact K} ∘
        ((↑) : BrownianPathSpace → NNReal → ℝ)) := by
  -- Proof comment: use the compact-convergence embedding together with the closedness of the set
  -- of continuous functions inside `UniformOnFun`.
  refine ⟨?_, ?_⟩
  · exact (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
        (α := NNReal) (β := ℝ)).isEmbedding
  · change
      IsClosed
        (Set.range
          (ContinuousMap.toUniformOnFunIsCompact :
            BrownianPathSpace → UniformOnFun NNReal ℝ {K : Set NNReal | IsCompact K}))
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    change
      IsClosed
        {f : UniformOnFun NNReal ℝ {K : Set NNReal | IsCompact K} |
          Continuous (UniformOnFun.toFun {K : Set NNReal | IsCompact K} f)}
    exact UniformOnFun.isClosed_setOfPred_continuous
      (𝔖 := {K : Set NNReal | IsCompact K}) (β := ℝ)
      CompactlyCoherentSpace.isCoherentWith

/-- The dyadic control set is uniformly equicontinuous on each compact
interval. -/
private lemma BrownianPathSpace.dyadicControlSet_equicontinuous (K0 : NNReal) (δ : ℕ → ℕ → NNReal)
    (hδ : ∀ N k, 0 < δ N k) (N : ℕ) :
    UniformEquicontinuousOn ((↑) : BrownianPathSpace.dyadicControlSet K0 δ → NNReal → ℝ)
      (Set.Icc (0 : NNReal) N) := by
  rw [← uniformEquicontinuous_restrict_iff ((↑) : BrownianPathSpace.dyadicControlSet K0 δ → NNReal → ℝ)]
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hGeom :
      Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k) atTop (nhds (0 : ℝ≥0∞)) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  -- Proof comment: use strict eventual smallness of the dyadic tail so the final coercion back to
  -- `ℝ` can use `ENNReal.ofReal_lt_ofReal_iff`.
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 <|
    hGeom.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)
  have hkε : (((1 / 2 : NNReal) ^ k : NNReal) : ℝ) < ε := by
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp <| by
      simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow, one_div, ENNReal.coe_inv_two]
        using hk k le_rfl
  refine ⟨δ N k, hδ N k, ?_⟩
  intro x y hxy i
  have hxy_le : dist (x : NNReal) y ≤ δ N k := le_of_lt hxy
  have hdist_le :
      ‖i.1 x - i.1 y‖₊ ≤ ((1 / 2 : NNReal) ^ k) := by
    exact (BrownianPathSpace.nnnorm_sub_le_oscillation N i.1 (δ N k) x y hxy_le).trans (i.2.2 N k)
  have hdist_lt : ((‖i.1 x - i.1 y‖₊ : NNReal) : ℝ) < ε := lt_of_le_of_lt hdist_le hkε
  simpa [Real.dist_eq] using hdist_lt

/-- The dyadic control set has compact closure once every mesh is
strictly positive. -/
private lemma BrownianPathSpace.isCompact_closure_dyadicControlSet (K0 : NNReal) (δ : ℕ → ℕ → NNReal)
    (hδ : ∀ N k, 0 < δ N k) :
    IsCompact (closure (BrownianPathSpace.dyadicControlSet K0 δ)) := by
  have h0 :
      Bornology.IsBounded ((fun ω : BrownianPathSpace ↦ ω 0) '' BrownianPathSpace.dyadicControlSet K0 δ) := by
    have hEvalSub :
        ((fun ω : BrownianPathSpace ↦ ω 0) '' BrownianPathSpace.dyadicControlSet K0 δ) ⊆ Metric.closedBall (0 : ℝ) K0 := by
      rintro x ⟨ω, hω, rfl⟩
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hω.1
    exact Metric.isBounded_closedBall.subset hEvalSub
  -- Proof comment: apply Arzelà--Ascoli directly to the dyadic control family, using the explicit
  -- dyadic oscillation bounds for equicontinuity and the time-zero bound for pointwise compactness.
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (ι := BrownianPathSpace) (X := NNReal) (α := ℝ)
    (F := ((↑) : BrownianPathSpace → NNReal → ℝ))
    (𝔖 := {K : Set NNReal | IsCompact K}) ?_ BrownianPathSpace.isClosedEmbedding_toUniformOnFun
    (s := BrownianPathSpace.dyadicControlSet K0 δ) ?_ ?_
  · intro K hK
    exact hK
  · intro K hK
    rcases NNReal.exists_nat_Icc_superset_of_isCompact hK with ⟨N, hKN⟩
    have hEqIcc := BrownianPathSpace.dyadicControlSet_equicontinuous K0 δ hδ N
    exact (hEqIcc.mono hKN).equicontinuousOn
  · intro K hK x hx
    rcases NNReal.exists_nat_Icc_superset_of_isCompact hK with ⟨N, hKN⟩
    have hEqIcc := BrownianPathSpace.dyadicControlSet_equicontinuous K0 δ hδ N
    have hBound :=
      BrownianPathSpace.bounded_eval_of_equicontinuous
        (A := BrownianPathSpace.dyadicControlSet K0 δ) N h0 hEqIcc (hKN hx)
    obtain ⟨R, hR⟩ := hBound.subset_closedBall (0 : ℝ)
    refine ⟨Metric.closedBall (0 : ℝ) R, isCompact_closedBall (0 : ℝ) R, ?_⟩
    intro ω hω
    exact hR ⟨ω, hω, rfl⟩

/-- A countable family with the dyadic bound
`μ (s n) ≤ ε / 2^(n+1)` has total union measure at most `ε`. -/
private lemma BrownianPathSpace.measure_iUnion_le_dyadic {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ε : ℝ≥0∞) (s : ℕ → Set α)
    (hs : ∀ n : ℕ, μ (s n) ≤ ε / 2 ^ (n + 1)) :
    μ (⋃ n, s n) ≤ ε := by
  -- Proof comment: dominate the union by the series of the dyadic bounds, then sum the geometric
  -- series explicitly.
  calc
    μ (⋃ n, s n) ≤ ∑' n : ℕ, μ (s n) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ε / 2 ^ (n + 1) := ENNReal.tsum_le_tsum hs
    _ = ∑' n : ℕ, ε * ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
      congr with n
      simp [div_eq_mul_inv, ENNReal.inv_pow]
    _ = ε * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
      rw [ENNReal.tsum_mul_left]
    _ = ε := by
      have hGeom :
          ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) = ((2 : ℝ≥0∞)⁻¹) * 2 := by
        simpa only [ENNReal.one_sub_inv_two, inv_inv] using
          (ENNReal.tsum_geometric_add_one ((2 : ℝ≥0∞)⁻¹))
      rw [hGeom]
      have hOne : ((2 : ℝ≥0∞)⁻¹) * 2 = 1 := by
        simpa using ENNReal.inv_mul_cancel
          (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
          (show (2 : ℝ≥0∞) ≠ ∞ by simp)
      simp [hOne]

/-- The double dyadic error budget
`ε / 2^(N+k+3)` controls the measure of the full bad-event union by `ε / 2`. -/
private lemma BrownianPathSpace.measure_iUnion₂_le_dyadic {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ε : ℝ≥0∞) (s : ℕ → ℕ → Set α)
    (hs : ∀ N k : ℕ, μ (s N k) ≤ ε / 2 ^ (N + k + 3)) :
    μ (⋃ N, ⋃ k, s N k) ≤ ε / 2 := by
  -- Proof comment: first sum the inner dyadic budget in `k`, leaving the outer dyadic budget in
  -- `N`, and then apply the one-parameter estimate a second time.
  refine BrownianPathSpace.measure_iUnion_le_dyadic (ε := ε / 2) (s := fun N ↦ ⋃ k, s N k) ?_
  intro N
  have hinner :
      μ (⋃ k, s N k) ≤ ε / 2 ^ (N + 2) := by
    refine BrownianPathSpace.measure_iUnion_le_dyadic (ε := ε / 2 ^ (N + 2)) (s := s N) ?_
    intro k
    calc
      μ (s N k) ≤ ε / 2 ^ (N + k + 3) := hs N k
      _ = (ε / 2 ^ (N + 2)) / 2 ^ (k + 1) := by
        have hNat : N + k + 3 = (N + 2) + (k + 1) := by
          omega
        rw [hNat, pow_add]
        simp [div_eq_mul_inv, ENNReal.mul_inv, mul_left_comm, mul_comm]
  calc
    μ (⋃ k, s N k) ≤ ε / 2 ^ (N + 2) := hinner
    _ = (ε / 2) / 2 ^ (N + 1) := by
      have hNat : N + 2 = 1 + (N + 1) := by
        omega
      rw [hNat, pow_add]
      simp [div_eq_mul_inv, ENNReal.mul_inv, mul_assoc]

/-- Leaving the dyadic control set means either the initial value or one
oscillation bound fails. -/
private lemma BrownianPathSpace.compl_dyadicControlSet_subset (K0 : NNReal) (δ : ℕ → ℕ → NNReal) :
    (BrownianPathSpace.dyadicControlSet K0 δ)ᶜ ⊆
      {ω | K0 < |ω 0|} ∪
        ⋃ N, ⋃ k, {ω | ((1 / 2 : NNReal) ^ k) < compactIntervalOscillation N ω (δ N k)} := by
  -- Proof comment: unpack the negation of the defining conjunction for `BrownianPathSpace.dyadicControlSet`.
  intro ω hω
  by_cases h0 : K0 < |ω 0|
  · exact Or.inl h0
  · right
    have h0' : |ω 0| ≤ K0 := not_lt.mp h0
    have hFail : ¬ ∀ N k, compactIntervalOscillation N ω (δ N k) ≤ ((1 / 2 : NNReal) ^ k) := by
      intro hAll
      exact hω ⟨h0', hAll⟩
    classical
    have hFailN := not_forall.mp hFail
    rcases hFailN with ⟨N, hFailN⟩
    have hFailK := not_forall.mp hFailN
    rcases hFailK with ⟨k, hk⟩
    exact mem_iUnion.2 ⟨N, mem_iUnion.2 ⟨k, not_le.mp hk⟩⟩

/-- Compact closure of the path-law family yields one compact path-space
witness with uniformly small complement measure. -/
private lemma BrownianPathSpace.exists_compact_compl_le {ι : Type u}
    (P : ι → ProbabilityMeasure BrownianPathSpace) (hCompact : IsCompact (closure (Set.range P))) :
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set BrownianPathSpace, IsCompact K ∧ ∀ i, ((P i : Measure BrownianPathSpace) Kᶜ ≤ ε) := by
  intro ε hε
  have hViews :
      {((ν : ProbabilityMeasure BrownianPathSpace) : Measure BrownianPathSpace) | ν ∈ Set.range P} =
        Set.range (fun i ↦ (P i : Measure BrownianPathSpace)) := by
    ext μ
    constructor
    · rintro ⟨ν, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨P i, ⟨i, rfl⟩, rfl⟩
  have htight : IsTightMeasureSet (Set.range fun i ↦ (P i : Measure BrownianPathSpace)) := by
    rw [← hViews]
    -- Local instance justification (noncanonical choice): The reverse Prokhorov theorem uses a complete metric, so choose one inducing the original compact-open topology for this application.
    let := TopologicalSpace.upgradeIsCompletelyMetrizable BrownianPathSpace
    exact MeasureTheory.isTightMeasureSet_of_isCompact_closure (S := Set.range P) hCompact
  obtain ⟨K, hKCompact, hKBound⟩ :=
    (MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) ε hε
  refine ⟨K, hKCompact, ?_⟩
  intro i
  -- Proof comment: specialize the uniform tightness witness to the measure `(P i : Measure _)`.
  exact hKBound _ ⟨i, rfl⟩

/-- A bound on the probability of any set also bounds its measure after coercion to `ENNReal`. -/
private lemma BrownianPathSpace.measure_le_of_probability_le {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) {s : Set α} {r : NNReal} (h : μ s ≤ r) :
    ((μ : Measure α) s ≤ (r : ℝ≥0∞)) := by
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.coe_le_coe.mpr h

/-- Relative compactness of the path-law family implies tightness of the
initial-value laws. -/
private lemma BrownianPathSpace.initial_tight_of_compact {ι : Type u}
    (P : ι → ProbabilityMeasure BrownianPathSpace) (hCompact : IsCompact (closure (Set.range P))) :
    initial_value_laws_tight P := by
  refine (BrownianPathSpace.initial_value_laws_tight_iff P).2 ?_
  intro ε hε
  -- Proof comment: choose one compact path set capturing all but `ε` mass, then bound the bad
  -- time-zero event by the complement of that compact set.
  obtain ⟨K, hKCompact, hKBound⟩ :=
    BrownianPathSpace.exists_compact_compl_le P hCompact
      (ε : ℝ≥0∞) (by exact_mod_cast hε)
  obtain ⟨K0, hK0Pos, hK0Bound⟩ := BrownianPathSpace.exists_evalZero_bound K hKCompact
  refine ⟨K0, hK0Pos, ?_⟩
  intro i
  have hBadSubset : {ω | (K0 : ℝ) < |ω 0|} ⊆ Kᶜ := by
    intro ω hω
    rw [Set.mem_compl_iff]
    intro hωK
    exact (not_lt_of_ge (hK0Bound ω hωK)) (by simpa using hω)
  have hBadMeasure :
      ((P i : Measure BrownianPathSpace) {ω | (K0 : ℝ) < |ω 0|}) ≤ (ε : ℝ≥0∞) := by
    calc
      ((P i : Measure BrownianPathSpace) {ω | (K0 : ℝ) < |ω 0|})
          ≤ ((P i : Measure BrownianPathSpace) Kᶜ) := measure_mono hBadSubset
      _ ≤ (ε : ℝ≥0∞) := hKBound i
  apply ENNReal.coe_le_coe.mp
  rwa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

/-- Relative compactness of the path-law family implies uniformly small
compact-interval oscillation probabilities. -/
private lemma BrownianPathSpace.small_oscillation_of_compact {ι : Type u}
    (P : ι → ProbabilityMeasure BrownianPathSpace) (hCompact : IsCompact (closure (Set.range P))) :
    uniformly_small_compact_interval_path_oscillation_probabilities P := by
  intro η ε hη hε N
  -- Proof comment: the same compact witness controls oscillations on `[0,N]`, so the bad
  -- oscillation event again sits inside the compact complement.
  obtain ⟨K, hKCompact, hKBound⟩ :=
    BrownianPathSpace.exists_compact_compl_le P hCompact
      (ε : ℝ≥0∞) (by exact_mod_cast hε)
  obtain ⟨δ, hδPos, hδBound⟩ := BrownianPathSpace.exists_oscillation_le_of_isCompact K hKCompact N η hη
  refine ⟨δ, hδPos, ?_⟩
  intro i
  have hBadSubset : {ω | η < compactIntervalOscillation N ω δ} ⊆ Kᶜ := by
    intro ω hω
    rw [Set.mem_compl_iff]
    intro hωK
    exact (not_lt_of_ge (hδBound ω hωK)) hω
  have hBadMeasure :
      ((P i : Measure BrownianPathSpace) {ω | η < compactIntervalOscillation N ω δ}) ≤ (ε : ℝ≥0∞) := by
    calc
      ((P i : Measure BrownianPathSpace) {ω | η < compactIntervalOscillation N ω δ})
          ≤ ((P i : Measure BrownianPathSpace) Kᶜ) := measure_mono hBadSubset
      _ ≤ (ε : ℝ≥0∞) := hKBound i
  apply ENNReal.coe_le_coe.mp
  rwa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

/-- Relative compactness of the path-law family yields the two textbook
control conditions. -/
private lemma BrownianPathSpace.controls_of_compact {ι : Type u}
    (P : ι → ProbabilityMeasure BrownianPathSpace) (hCompact : IsCompact (closure (Set.range P))) :
    initial_value_laws_tight P ∧
      uniformly_small_compact_interval_path_oscillation_probabilities P := by
  -- Proof comment: combine the separate compact-witness consequences for time `0` and oscillation.
  exact ⟨BrownianPathSpace.initial_tight_of_compact P hCompact,
    BrownianPathSpace.small_oscillation_of_compact P hCompact⟩

/-- A family of continuous path laws has compact weak closure if its time-zero laws are tight
and its compact-interval oscillation probabilities are uniformly small. -/
lemma isCompact_closure_path_measure_family_of_controls {ι : Type u}
    (P : ι → ProbabilityMeasure BrownianPathSpace)
    (hInit : initial_value_laws_tight P)
    (hOsc : uniformly_small_compact_interval_path_oscillation_probabilities P) :
    IsCompact (closure (Set.range P)) := by
  refine isCompact_closure_of_isTightMeasureSet (S := Set.range P) ?_
  rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεTop : ε = ∞
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro μ hμ
    simp [hεTop]
  lift ε to NNReal using hεTop with ε'
  have hε' : 0 < ε' := by
    exact_mod_cast hε
  have hInit' := (BrownianPathSpace.initial_value_laws_tight_iff P).mp hInit
  obtain ⟨K0, hK0Pos, hK0Bound⟩ := hInit' (ε' / 2) (by positivity)
  have hOscChoice :
      ∀ N k : ℕ, ∃ δ : NNReal, 0 < δ ∧
        ∀ i, P i {ω | ((1 / 2 : NNReal) ^ k) < compactIntervalOscillation N ω δ} ≤
          ε' / 2 ^ (N + k + 3) := by
    intro N k
    exact hOsc ((1 / 2 : NNReal) ^ k) (ε' / 2 ^ (N + k + 3)) (by positivity) (by positivity) N
  choose δ hδPos hδBound using hOscChoice
  let badOsc : ℕ → ℕ → Set BrownianPathSpace := fun N k ↦
    {ω | ((1 / 2 : NNReal) ^ k) < compactIntervalOscillation N ω (δ N k)}
  let controlSet : Set BrownianPathSpace := BrownianPathSpace.dyadicControlSet K0 δ
  have hControlCompact : IsCompact (closure controlSet) := by
    -- Proof comment: the dyadic mesh choices are designed exactly so the imported
    -- Arzelà--Ascoli criterion applies to the control set.
    simpa [controlSet] using BrownianPathSpace.isCompact_closure_dyadicControlSet K0 δ hδPos
  refine ⟨closure controlSet, hControlCompact, ?_⟩
  intro μ hμ
  rcases hμ with ⟨ν, hνRange, rfl⟩
  rcases hνRange with ⟨i, rfl⟩
  have hInitBoundMeasure :
      ((P i : Measure BrownianPathSpace) {ω | K0 < |ω 0|}) ≤ (ε' : ℝ≥0∞) / 2 := by
    simpa [ENNReal.coe_div (by norm_num : (2 : NNReal) ≠ 0)] using
      BrownianPathSpace.measure_le_of_probability_le (P i) (hK0Bound i)
  have hOscUnionBound :
      ((P i : Measure BrownianPathSpace) (⋃ N, ⋃ k, badOsc N k)) ≤ (ε' : ℝ≥0∞) / 2 := by
    -- Proof comment: sum the dyadic oscillation error budget first in `k` and then in `N`.
    refine BrownianPathSpace.measure_iUnion₂_le_dyadic (μ := (P i : Measure BrownianPathSpace))
      (ε := (ε' : ℝ≥0∞)) (s := badOsc) ?_
    intro N k
    have hDenom : (2 : NNReal) ^ (N + k + 3) ≠ 0 := by positivity
    simpa [ENNReal.coe_div hDenom] using
      BrownianPathSpace.measure_le_of_probability_le (P i) (s := badOsc N k)
        (r := ε' / 2 ^ (N + k + 3)) (hδBound N k i)
  have hControlCompl :
      ((P i : Measure BrownianPathSpace) controlSetᶜ) ≤ (ε' : ℝ≥0∞) := by
    calc
      ((P i : Measure BrownianPathSpace) controlSetᶜ)
          ≤ ((P i : Measure BrownianPathSpace) ({ω | K0 < |ω 0|} ∪ ⋃ N, ⋃ k, badOsc N k)) := by
            refine measure_mono ?_
            simpa [controlSet, badOsc] using BrownianPathSpace.compl_dyadicControlSet_subset K0 δ
      _ ≤ ((P i : Measure BrownianPathSpace) {ω | K0 < |ω 0|}) +
            ((P i : Measure BrownianPathSpace) (⋃ N, ⋃ k, badOsc N k)) :=
          measure_union_le _ _
      _ ≤ (ε' : ℝ≥0∞) / 2 + (ε' : ℝ≥0∞) / 2 := add_le_add hInitBoundMeasure hOscUnionBound
      _ = (ε' : ℝ≥0∞) := ENNReal.add_halves _
  calc
    ((P i : Measure BrownianPathSpace) (closure controlSet)ᶜ)
        ≤ ((P i : Measure BrownianPathSpace) controlSetᶜ) :=
          measure_mono (compl_subset_compl.mpr subset_closure)
    _ ≤ (ε' : ℝ≥0∞) := hControlCompl

/-- A family of probability measures on `C([0,∞))`, represented here by
`ContinuousMap NNReal ℝ`, is weakly relatively compact iff the initial-value laws are tight and
the compact-interval oscillation probabilities are uniformly small. -/
-- Proof sketch: for the forward implication, combine Prokhorov tightness with the compact-set
-- characterization of relatively compact subsets of the continuous path space via Arzelà--Ascoli.
-- For the reverse implication, use the two stated bounds to build compact subsets capturing all
-- but `ε` mass uniformly in the family, and conclude by Prokhorov's theorem.
theorem BrownianPathSpace.isCompact_closure_range_iff {ι : Type u}
    (P : ι → ProbabilityMeasure BrownianPathSpace) :
    IsCompact (closure (Set.range P)) ↔
      initial_value_laws_tight P ∧
        uniformly_small_compact_interval_path_oscillation_probabilities P := by
  constructor
  · exact BrownianPathSpace.controls_of_compact P
  · rintro ⟨hInit, hOsc⟩
    exact isCompact_closure_path_measure_family_of_controls P hInit hOsc

namespace BrownianPathSpace

end BrownianPathSpace
