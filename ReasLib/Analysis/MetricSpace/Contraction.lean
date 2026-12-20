/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yi Yuan, Zaiwen Wen, Yifan Bai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Basic.Real.Basic
import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Contractions of metric spaces

Contraction, strict contraction, and contraction-constant predicates for self-maps of
metric spaces.
-/

universe u

/-- A self-map `f : X → X` of a metric space is a contraction if it is 1-Lipschitz,
i.e. `dist (f x) (f y) ≤ dist x y` for all `x y : X`. -/
@[expose] public def IsContraction {X : Type u} [MetricSpace X] (f : X → X) : Prop :=
  ∀ x y : X, dist (f x) (f y) ≤ dist x y

/-- A self-map `f : X → X` of a metric space is a strict contraction if it has a
contraction constant `c` with `0 < c < 1`. -/
@[expose] public def IsStrictContraction {X : Type u} [MetricSpace X] (f : X → X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y

/-- A real number `c` is a contraction constant of a self-map `f : X → X` of a metric
space if `0 < c < 1` and `dist (f x) (f y) ≤ c * dist x y` for all `x y : X`. -/
@[expose] public def IsContractionConstant {X : Type u} [MetricSpace X] (f : X → X) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y

/-- A map between pseudometric spaces is a contraction when it is Lipschitz
with some nonnegative constant strictly less than one. -/
@[expose] public def IsLipschitzContraction {X : Type u} {Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∃ k : NNReal, (k : ℝ) < 1 ∧ LipschitzWith k f

/-- A Lipschitz contraction on a nonempty complete metric space has a unique fixed point. -/
public theorem existsUnique_fixedPoint_of_lipschitzContraction
    {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (φ : X → X) (hφ : IsLipschitzContraction φ) :
    ∃! x : X, Function.IsFixedPt φ x := by
  rcases hφ with ⟨k, hk_lt, hk_lip⟩
  have hk : ContractingWith k φ := ⟨by exact_mod_cast hk_lt, hk_lip⟩
  refine ⟨ContractingWith.fixedPoint (f := φ) hk, ?_, ?_⟩
  · exact ContractingWith.fixedPoint_isFixedPt (f := φ) hk
  · intro y hy
    exact ContractingWith.fixedPoint_unique (f := φ) hk hy

namespace ContractingWith

open Function

variable {X : Type u} [MetricSpace X] [Nonempty X] [CompleteSpace X]
variable {β : NNReal} {T : X → X}

private theorem fixedPoints_eq_singleton_fixedPoint (hT : ContractingWith β T) :
    fixedPoints T = {hT.fixedPoint T} := by
  ext y
  rw [mem_fixedPoints, Set.mem_singleton_iff]
  constructor
  · exact hT.fixedPoint_unique
  · rintro rfl
    exact hT.fixedPoint_isFixedPt

private theorem dist_iterate_succ_fixedPoint_le (hT : ContractingWith β T) (x₀ : X) :
    ∀ n : ℕ,
      dist (T^[n + 1] x₀) (hT.fixedPoint T) ≤ β * dist (T^[n] x₀) (hT.fixedPoint T) := by
  intro n
  simpa [iterate_succ_apply', hT.fixedPoint_isFixedPt.eq] using
    hT.dist_le_mul (T^[n] x₀) (hT.fixedPoint T)

private theorem dist_iterate_fixedPoint_le_geometric (hT : ContractingWith β T) (x₀ : X) :
    ∀ n : ℕ,
      dist (T^[n] x₀) (hT.fixedPoint T) ≤ β ^ n * dist x₀ (hT.fixedPoint T) := by
  intro n
  simpa [(hT.fixedPoint_isFixedPt.iterate n).eq] using
    (hT.toLipschitzWith.iterate n).dist_le_mul x₀ (hT.fixedPoint T)

/-- In a nonempty complete metric space, the distance from a trial point to a contraction's
fixed point is bounded below and above by the residual distance to its image divided by
`1 + β` and `1 - β`, respectively. -/
public theorem dist_fixedPoint_bounds (hT : ContractingWith β T) (x₀ : X) :
    dist x₀ (T x₀) / (1 + β) ≤ dist x₀ (hT.fixedPoint T) ∧
      dist x₀ (hT.fixedPoint T) ≤ dist x₀ (T x₀) / (1 - β) := by
  constructor
  · have hstep :
        dist (hT.fixedPoint T) (T x₀) ≤ β * dist x₀ (hT.fixedPoint T) := by
      simpa only [hT.fixedPoint_isFixedPt.eq, dist_comm (hT.fixedPoint T) x₀] using
        hT.dist_le_mul (hT.fixedPoint T) x₀
    have hsum :
        dist x₀ (T x₀) ≤ (1 + β) * dist x₀ (hT.fixedPoint T) := by
      calc
        dist x₀ (T x₀) ≤ dist x₀ (hT.fixedPoint T) + dist (hT.fixedPoint T) (T x₀) :=
          dist_triangle _ _ _
        _ ≤ dist x₀ (hT.fixedPoint T) + β * dist x₀ (hT.fixedPoint T) :=
          add_le_add_right hstep _
        _ = (1 + β) * dist x₀ (hT.fixedPoint T) := by
          rw [add_mul, one_mul]
    have hpos : (0 : ℝ) < 1 + β := by
      positivity
    exact (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hsum)
  · exact hT.dist_fixedPoint_le x₀

/-- The Banach–Picard estimates for a contraction with constant `β` on a nonempty complete metric
space. The unique fixed point satisfies the one-step, geometric, a priori, a posteriori, and
initial two-sided error bounds for every starting point. -/
public theorem exists_fixedPoint_with_iterate_bounds (hT : ContractingWith β T) :
    ∃ x : X,
      fixedPoints T = {x} ∧
      (∀ x₀ : X, ∀ n : ℕ, dist (T^[n + 1] x₀) x ≤ β * dist (T^[n] x₀) x) ∧
      (∀ x₀ : X, ∀ n : ℕ, dist (T^[n] x₀) x ≤ β ^ n * dist x₀ x) ∧
      (∀ x₀ : X, ∀ n : ℕ,
        dist (T^[n] x₀) x ≤ dist x₀ (T x₀) * (β : ℝ) ^ n / (1 - β)) ∧
      (∀ x₀ : X, ∀ n : ℕ,
        dist (T^[n] x₀) x ≤ dist (T^[n] x₀) (T^[n + 1] x₀) / (1 - β)) ∧
      ∀ x₀ : X,
        dist x₀ (T x₀) / (1 + β) ≤ dist x₀ x ∧
          dist x₀ x ≤ dist x₀ (T x₀) / (1 - β) := by
  refine ⟨hT.fixedPoint T, fixedPoints_eq_singleton_fixedPoint hT, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₀ n
    exact dist_iterate_succ_fixedPoint_le hT x₀ n
  · intro x₀ n
    exact dist_iterate_fixedPoint_le_geometric hT x₀ n
  · intro x₀ n
    simpa using hT.apriori_dist_iterate_fixedPoint_le x₀ n
  · intro x₀ n
    simpa using hT.aposteriori_dist_iterate_fixedPoint_le x₀ n
  · intro x₀
    exact hT.dist_fixedPoint_bounds x₀

end ContractingWith

open Filter Function

/-- The tail sum of the nonnegative coefficient sequence controlling the iterate distances. -/
public noncomputable abbrev iterateBoundTail (β : ℕ → NNReal) (n : ℕ) : NNReal :=
  ∑' m, β (n + m)

/-- The zeroth tail of the iterate-bound coefficients is the full sum of the series. -/
-- Proof sketch: unfold `iterateBoundTail`; for `n = 0` the shifted series is exactly
-- the original series.
public theorem iterateBoundTail_zero (β : ℕ → NNReal) :
    iterateBoundTail β 0 = ∑' n, β n := by
  -- Unfold the tail definition and simplify the zero shift.
  simp [iterateBoundTail]

/-- The iterate-distance hypothesis bounds the successive increments of
the orbit of `x₀`. -/
private lemma iterate_successive_dist_le {X : Type u} [MetricSpace X] {T : X → X}
    {β : ℕ → NNReal}
    (hiterate : ∀ n : ℕ, ∀ x y : X,
      dist (T^[n] x) (T^[n] y) ≤ (β n : ℝ) * dist x y) (x₀ : X) :
    ∀ n : ℕ, dist (T^[n] x₀) (T^[n + 1] x₀) ≤ (β n : ℝ) * dist x₀ (T x₀) := by
  intro n
  -- Rewrite the next iterate so the given `n`-step estimate applies directly to `x₀` and `T x₀`.
  simpa [Nat.succ_eq_add_one, Function.iterate_succ_apply] using hiterate n x₀ (T x₀)

/-- The distance between two fixed points is bounded by the same distance
times each iterate coefficient. -/
private lemma fixed_point_dist_le_mul_beta {X : Type u} [MetricSpace X] {T : X → X}
    {β : ℕ → NNReal}
    (hiterate : ∀ n : ℕ, ∀ x y : X,
      dist (T^[n] x) (T^[n] y) ≤ (β n : ℝ) * dist x y) {x y : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) :
    ∀ n : ℕ, dist x y ≤ (β n : ℝ) * dist x y := by
  intro n
  -- Each iterate fixes both points, so the iterate-distance bound collapses back to `dist x y`.
  simpa [(hx.iterate n).eq, (hy.iterate n).eq] using hiterate n x y

/-- The real tail sum of the weighted coefficients is the coefficient
tail multiplied by the fixed scalar. -/
private lemma iterate_tail_sum_as_bound (β : ℕ → NNReal) (n : ℕ) (c : ℝ) :
    (∑' m, ((β (n + m) : ℝ) * c)) = (iterateBoundTail β n : ℝ) * c := by
  -- Pull the scalar out of the series, then identify the remaining tail sum with the NNReal tail.
  rw [tsum_mul_right, iterateBoundTail, ← NNReal.coe_tsum]

/-- If a self-map of a complete metric space has iterates whose pairwise distances
are bounded by a summable nonnegative sequence, then every orbit converges to the unique fixed
point `x`. The error at step `n` is bounded by the coefficient tail at `n` times the first-step
distance `dist x₀ (T x₀)`. -/
-- Proof sketch: apply the iterate-distance estimate with `y = T x₀` to show that the orbit
-- `(fun n ↦ T^[n] x₀)` has summable successive distances, hence is Cauchy; completeness gives a
-- limit `x`. Then use the `n = 1` bound and continuity of the limit along the orbit to prove
-- `T x = x`, apply the bound to two fixed points and choose `n` with `β n < 1` to get uniqueness,
-- and finally bound `dist (T^[n] x₀) x` by the tail sum of the successive-distance estimate.
public theorem exists_fixedPoint_of_summable_iterate_bound {X : Type u} [MetricSpace X]
    [CompleteSpace X] {T : X → X} {β : ℕ → NNReal} (hβ : Summable β)
    (hiterate : ∀ n : ℕ, ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ (β n : ℝ) * dist x y) (x₀ : X) :
    ∃ x : X,
      IsFixedPt T x ∧
      (∀ ⦃y : X⦄, IsFixedPt T y → y = x) ∧
      Tendsto (fun n ↦ T^[n] x₀) atTop (nhds x) ∧
      ∀ n : ℕ, dist (T^[n] x₀) x ≤ (iterateBoundTail β n : ℝ) * dist x₀ (T x₀) := by
  -- The orbit increments are controlled by the summable coefficient sequence times the first step.
  have hstep :
      ∀ n : ℕ, dist (T^[n] x₀) (T^[n + 1] x₀) ≤ (β n : ℝ) * dist x₀ (T x₀) :=
    iterate_successive_dist_le hiterate x₀
  have hsummable_dist : Summable (fun n ↦ (β n : ℝ) * dist x₀ (T x₀)) := by
    -- Coercing the NNReal series to `ℝ` preserves summability, and scalar multiplication preserves
    -- it as well.
    exact ((NNReal.summable_coe).2 hβ).mul_right (dist x₀ (T x₀))
  have hcauchy : CauchySeq (fun n ↦ T^[n] x₀) :=
    cauchySeq_of_dist_le_of_summable (fun n ↦ (β n : ℝ) * dist x₀ (T x₀)) hstep hsummable_dist
  obtain ⟨x, hx_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hT_lipschitz : LipschitzWith (β 1) T := by
    -- The case `n = 1` of the hypothesis says exactly that `T` is Lipschitz.
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    simpa using hiterate 1 y z
  have hx_fixed : IsFixedPt T x :=
    isFixedPt_of_tendsto_iterate hx_tendsto hT_lipschitz.continuous.continuousAt
  refine ⟨x, ?_⟩
  refine ⟨hx_fixed, ?_, hx_tendsto, ?_⟩
  · intro y hy_fixed
    -- Choose an iterate with coefficient strictly below `1`; then the fixed-point distance
    -- estimate forces the distance to vanish.
    have hβ_lt_one : ∀ᶠ n in atTop, β n < 1 := by
      have hmem : Set.Iio (1 : NNReal) ∈ nhds (0 : NNReal) := by
        exact Iio_mem_nhds (by simp)
      exact (NNReal.tendsto_atTop_zero_of_summable hβ) hmem
    rcases (eventually_atTop.1 hβ_lt_one) with ⟨n, hn⟩
    have hdist_le : dist x y ≤ (β n : ℝ) * dist x y :=
      fixed_point_dist_le_mul_beta hiterate hx_fixed hy_fixed n
    have hβn_lt : (β n : ℝ) < 1 := by
      exact_mod_cast hn n le_rfl
    have hxy : x = y := by
      by_contra hxy
      have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
      nlinarith
    simpa [eq_comm] using hxy
  · intro n
    -- Apply the standard distance-to-limit estimate to the orbit and rewrite the tail series into
    -- the coefficient tail.
    calc
      dist (T^[n] x₀) x ≤ ∑' m, ((β (n + m) : ℝ) * dist x₀ (T x₀)) := by
        exact dist_le_tsum_of_dist_le_of_tendsto
          (fun m ↦ (β m : ℝ) * dist x₀ (T x₀)) hstep hsummable_dist hx_tendsto n
      _ = (iterateBoundTail β n : ℝ) * dist x₀ (T x₀) := by
        simpa using iterate_tail_sum_as_bound β n (dist x₀ (T x₀))

/-- A self-map of a metric space satisfying a distance bound with a real coefficient in
`[0, 1)` has an `NNReal` Lipschitz constant and is continuous. -/
public theorem contraction_has_lipschitz_and_continuous
    {X : Type*} [MetricSpace X] (f : X → X)
    (hcontract : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    (∃ K : NNReal, LipschitzWith K f) ∧ Continuous f := by
  rcases hcontract with ⟨c, hc0, _hc1, hdist⟩
  let K : NNReal := ⟨c, hc0⟩
  have hK : LipschitzWith K f := LipschitzWith.of_dist_le_mul hdist
  exact ⟨⟨K, hK⟩, hK.continuous⟩

/-- A real coefficient in `[0, 1)` bounding distances yields an `NNReal` contraction bound. -/
private lemma contractingWith_of_nonneg_constant
    {X : Type*} [MetricSpace X] (f : X → X)
    (hstrict : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    ∃ K : NNReal, ContractingWith K f := by
  rcases hstrict with ⟨c, hc0, hc1, hdist⟩
  let K : NNReal := ⟨c, hc0⟩
  refine ⟨K, ?_⟩
  refine ⟨?_, ?_⟩
  · change c < 1
    simpa [K] using hc1
  · refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    change dist (f x) (f y) ≤ c * dist x y
    exact hdist x y



/-- A contracting self-map of a nonempty complete metric space has a unique fixed point. -/
private lemma existsUnique_fixedPoint_of_contractingWith
    {X : Type*} [MetricSpace X] [hN : Nonempty X] [hC : CompleteSpace X]
    {f : X → X} {K : NNReal} (hfK : ContractingWith K f) :
    ∃! x : X, Function.IsFixedPt f x :=
  ⟨ContractingWith.fixedPoint f hfK, hfK.fixedPoint_isFixedPt,
    fun _ hy => hfK.fixedPoint_unique hy⟩

/-- A self-map of a metric space satisfying a distance bound with a real coefficient in
`[0, 1)` has at most one fixed point. If the space is nonempty and complete,
the map has exactly one fixed point. -/
public theorem contraction_mapping_theorem
    {X : Type*} [MetricSpace X] (f : X → X)
    (hstrict : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    (∀ x y : X, Function.IsFixedPt f x → Function.IsFixedPt f y → x = y) ∧
      (Nonempty X → CompleteSpace X → ∃! x : X, Function.IsFixedPt f x) := by
  rcases contractingWith_of_nonneg_constant f hstrict with ⟨K, hfK⟩
  constructor
  · intro x y hx hy
    exact hfK.fixedPoint_unique' hx hy
  · intro hN hC
    exact existsUnique_fixedPoint_of_contractingWith (hN := hN) (hC := hC) hfK

/-- A self-map of a nonempty complete metric space with a contraction coefficient in
`(0, 1)` has a unique fixed point, and the iterates from every starting point converge to it. -/
public theorem banach_fixed_point_theorem
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (f : X → X)
    (hcontract : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    ∃ xstar : X,
      Function.IsFixedPt f xstar ∧
        (∀ y : X, Function.IsFixedPt f y → y = xstar) ∧
          ∀ x0 : X,
            Filter.Tendsto (fun n : ℕ => Nat.iterate f n x0) Filter.atTop (nhds xstar) := by
  rcases hcontract with ⟨c, hc0, hc1, hdist⟩
  rcases contractingWith_of_nonneg_constant f ⟨c, le_of_lt hc0, hc1, hdist⟩ with ⟨K, hfK⟩
  exact ⟨ContractingWith.fixedPoint f hfK, hfK.fixedPoint_isFixedPt,
    fun _ hy => hfK.fixedPoint_unique hy, hfK.tendsto_iterate_fixedPoint⟩
