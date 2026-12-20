/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticRun
import ReasLib.Data.Finset.BlockPrefixes
import ReasLib.Optimization.Algorithms.SPIDER.BatchMoments
import ReasLib.Probability.Independence.IntegralBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean-square bounds for the SPIDER gradient estimator

The state entering a batch is determined by past samples and is independent
of the fresh batch. In a refresh iteration the raw gradient error has mean
square bounded by the oracle variance divided by the refresh batch size. Each
recursive update adds an error term bounded by the preceding squared step
times the squared mean-square Lipschitz constant divided by the update batch
size.

Radial clipping can only reduce the error to the true gradient in the
regularity region. Summing over a prefix with integrable squared steps counts
each step at most `Q` times, where `Q` is the refresh period. The resulting
bound also holds for almost-surely admissible prefixes.
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace LALM.StochasticRun.Trajectory

universe u v w

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {Param : Type*} {coeff : PositivePenaltyParameters Param}
variable {params : Param} {Q B b : ℕ+}

/-- Positivity of the proximal and penalty parameters
makes the explicit-gradient quadratic model's minimizer unique. -/
private lemma stepModelWithGradientMinimizerUnique
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (ρ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p q : EuclideanSpace ℝ (Fin n)) (hρ : 0 < ρ) (hβ : 0 < β)
    (hp : IsMinOn (stepModelWithGradient c g ρ β x multiplier) Set.univ p)
    (hq : IsMinOn (stepModelWithGradient c g ρ β x multiplier) Set.univ q) :
    p = q := by
  -- Represent the prescribed vector by a linear objective so the established
  -- deterministic stationarity and pairing lemmas apply without unfolding.
  let linearObjective : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ inner ℝ g y
  have hlinearDerivative :
      HasFDerivAt linearObjective (innerSL ℝ g) x := by
    simpa only [linearObjective, coe_innerSL_apply] using (innerSL ℝ g).hasFDerivAt
  have hlinearGradient : HasGradientAt linearObjective g x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hlinearDerivative
  have hgradient : gradient linearObjective x = g := hlinearGradient.gradient
  have hmodels :
      stepModel linearObjective c ρ β x multiplier =
        stepModelWithGradient c g ρ β x multiplier := by
    funext r
    rw [stepModel_eq_stepModelWithGradient, hgradient]
  have hpLinear :
      IsMinOn (stepModel linearObjective c ρ β x multiplier) Set.univ p := by
    simpa only [hmodels] using hp
  have hqLinear :
      IsMinOn (stepModel linearObjective c ρ β x multiplier) Set.univ q := by
    simpa only [hmodels] using hq
  have hpzero := stepModelGradient_eq_zero_of_minimizes linearObjective c ρ β
    x multiplier p hpLinear
  have hqzero := stepModelGradient_eq_zero_of_minimizes linearObjective c ρ β
    x multiplier q hqLinear
  have hpair := stepModelGradientPairing linearObjective c ρ β x multiplier p q
  rw [hpzero, hqzero, sub_self, inner_zero_left] at hpair
  have hpenaltyNonneg : 0 ≤ ρ * ‖fderiv ℝ c x (p - q)‖ ^ 2 :=
    mul_nonneg hρ.le (sq_nonneg _)
  have hproximalNonneg : 0 ≤ β * ‖p - q‖ ^ 2 :=
    mul_nonneg hβ.le (sq_nonneg _)
  have hproximalZero : β * ‖p - q‖ ^ 2 = 0 := by
    linarith
  have hstepNormSq : ‖p - q‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hproximalZero).resolve_left hβ.ne'
  -- The positive proximal coefficient forces the minimizers to coincide.
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hstepNormSq))

/-- Agreement of all samples used through iteration `k`
forces agreement of the recursive estimator and algorithmic state through that iteration. -/
private lemma state_eq_of_usedSamples_eq
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω ω' : Ω)
    (hsample : ∀ t ≤ k, ∀ i < max (B : ℕ) b,
      run.sample t i ω = run.sample t i ω') :
    SPIDER.rawEstimate oracle run.point run.sample Q B b k ω =
        SPIDER.rawEstimate oracle run.point run.sample Q B b k ω' ∧
      run.point k ω = run.point k ω' ∧
      run.multiplier k ω = run.multiplier k ω' ∧
      run.step k ω = run.step k ω' ∧
      run.point (k + 1) ω = run.point (k + 1) ω' ∧
      run.multiplier (k + 1) ω = run.multiplier (k + 1) ω' := by
  induction k with
  | zero =>
      -- At iteration zero the state is fixed, while the raw estimator only
      -- reads the first refresh batch.
      have hpoint : run.point 0 ω = run.point 0 ω' := by
        rw [run.point_zero, run.point_zero]
      have hmultiplier : run.multiplier 0 ω = run.multiplier 0 ω' := by
        rw [run.multiplier_zero, run.multiplier_zero]
      have hraw :
          SPIDER.rawEstimate oracle run.point run.sample Q B b 0 ω =
            SPIDER.rawEstimate oracle run.point run.sample Q B b 0 ω' := by
        rw [SPIDER.rawEstimate_of_refresh oracle run.point run.sample Q B b 0 ω (by simp),
          SPIDER.rawEstimate_of_refresh oracle run.point run.sample Q B b 0 ω' (by simp)]
        apply congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ (B : ℝ)⁻¹ • z)
        apply Finset.sum_congr rfl
        intro i hi
        have hiB : i < B := Finset.mem_range.mp hi
        rw [run.point_zero, run.point_zero,
          hsample 0 (Nat.zero_le 0) i
            (lt_of_lt_of_le hiB (Nat.le_max_left (B : ℕ) b))]
      have hestimate :
          SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b 0 ω =
            SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b 0 ω' := by
        rw [SPIDER.estimate_apply, SPIDER.estimate_apply, hraw]
      have hminimizesRight := run.minimizes_step 0 ω'
      rw [← hestimate, ← hpoint, ← hmultiplier] at hminimizesRight
      have hstep : run.step 0 ω = run.step 0 ω' :=
        stepModelWithGradientMinimizerUnique c _
          (@PositivePenaltyParameters.penalty _ coeff params)
          (@PositivePenaltyParameters.proximal _ coeff params) _ _ _ _
          (@PositivePenaltyParameters.rho_pos _ coeff params)
          (@PositivePenaltyParameters.beta_pos _ coeff params) (run.minimizes_step 0 ω)
          hminimizesRight
      have hpointSucc : run.point (0 + 1) ω = run.point (0 + 1) ω' := by
        calc
          run.point (0 + 1) ω = run.point 0 ω + run.step 0 ω := run.point_succ 0 ω
          _ = run.point 0 ω' + run.step 0 ω' := by rw [hpoint, hstep]
          _ = run.point (0 + 1) ω' := (run.point_succ 0 ω').symm
      have hmultiplierSucc :
          run.multiplier (0 + 1) ω = run.multiplier (0 + 1) ω' := by
        calc
          run.multiplier (0 + 1) ω =
              run.multiplier 0 ω + @PositivePenaltyParameters.penalty _ coeff params •
                c (run.point (0 + 1) ω) :=
            run.multiplier_succ 0 ω
          _ = run.multiplier 0 ω' + @PositivePenaltyParameters.penalty _ coeff params •
              c (run.point (0 + 1) ω') := by
            rw [hmultiplier, hpointSucc]
          _ = run.multiplier (0 + 1) ω' := (run.multiplier_succ 0 ω').symm
      exact ⟨hraw, hpoint, hmultiplier, hstep, hpointSucc, hmultiplierSucc⟩
  | succ k ih =>
      -- The induction hypothesis identifies the entire pre-batch state.
      have hsamplePrevious : ∀ t ≤ k, ∀ i < max (B : ℕ) b,
          run.sample t i ω = run.sample t i ω' := by
        intro t ht i hi
        exact hsample t (Nat.le.step ht) i hi
      obtain ⟨hrawPrevious, hpointPrevious, hmultiplierPrevious, hstepPrevious,
        hpoint, hmultiplier⟩ := ih hsamplePrevious
      have hraw :
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k + 1) ω =
            SPIDER.rawEstimate oracle run.point run.sample Q B b (k + 1) ω' := by
        by_cases hrefresh : (k + 1) % Q = 0
        · rw [SPIDER.rawEstimate_of_refresh oracle run.point run.sample Q B b (k + 1) ω
              hrefresh,
            SPIDER.rawEstimate_of_refresh oracle run.point run.sample Q B b (k + 1) ω'
              hrefresh]
          apply congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ (B : ℝ)⁻¹ • z)
          apply Finset.sum_congr rfl
          intro i hi
          have hiB : i < B := Finset.mem_range.mp hi
          rw [hpoint,
            hsample (k + 1) (Nat.le_refl (k + 1)) i
              (lt_of_lt_of_le hiB (Nat.le_max_left (B : ℕ) b))]
        · have hbatch :
              ∑ i ∈ Finset.range b,
                  (oracle.sampleGradient (run.point (k + 1) ω) (run.sample (k + 1) i ω) -
                    oracle.sampleGradient (run.point k ω) (run.sample (k + 1) i ω)) =
                ∑ i ∈ Finset.range b,
                  (oracle.sampleGradient (run.point (k + 1) ω') (run.sample (k + 1) i ω') -
                    oracle.sampleGradient (run.point k ω') (run.sample (k + 1) i ω')) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hib : i < b := Finset.mem_range.mp hi
            rw [hpoint, hpointPrevious,
              hsample (k + 1) (Nat.le_refl (k + 1)) i
                (lt_of_lt_of_le hib (Nat.le_max_right (B : ℕ) b))]
          rw [SPIDER.rawEstimate_of_update oracle run.point run.sample Q B b k ω hrefresh,
            SPIDER.rawEstimate_of_update oracle run.point run.sample Q B b k ω' hrefresh,
            hrawPrevious, hbatch]
      have hestimate :
          SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b (k + 1) ω =
            SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b (k + 1) ω' := by
        rw [SPIDER.estimate_apply, SPIDER.estimate_apply, hraw]
      have hminimizesRight := run.minimizes_step (k + 1) ω'
      rw [← hestimate, ← hpoint, ← hmultiplier] at hminimizesRight
      have hstep : run.step (k + 1) ω = run.step (k + 1) ω' :=
        stepModelWithGradientMinimizerUnique c _
          (@PositivePenaltyParameters.penalty _ coeff params)
          (@PositivePenaltyParameters.proximal _ coeff params) _ _ _ _
          (@PositivePenaltyParameters.rho_pos _ coeff params)
          (@PositivePenaltyParameters.beta_pos _ coeff params)
          (run.minimizes_step (k + 1) ω) hminimizesRight
      have hpointSucc :
          run.point ((k + 1) + 1) ω = run.point ((k + 1) + 1) ω' := by
        calc
          run.point ((k + 1) + 1) ω =
              run.point (k + 1) ω + run.step (k + 1) ω := run.point_succ (k + 1) ω
          _ = run.point (k + 1) ω' + run.step (k + 1) ω' := by rw [hpoint, hstep]
          _ = run.point ((k + 1) + 1) ω' := (run.point_succ (k + 1) ω').symm
      have hmultiplierSucc :
          run.multiplier ((k + 1) + 1) ω = run.multiplier ((k + 1) + 1) ω' := by
        calc
          run.multiplier ((k + 1) + 1) ω = run.multiplier (k + 1) ω +
              @PositivePenaltyParameters.penalty _ coeff params •
                c (run.point ((k + 1) + 1) ω) :=
            run.multiplier_succ (k + 1) ω
          _ = run.multiplier (k + 1) ω' +
              @PositivePenaltyParameters.penalty _ coeff params •
                c (run.point ((k + 1) + 1) ω') := by
            rw [hmultiplier, hpointSucc]
          _ = run.multiplier ((k + 1) + 1) ω' :=
            (run.multiplier_succ (k + 1) ω').symm
      exact ⟨hraw, hpoint, hmultiplier, hstep, hpointSucc, hmultiplierSucc⟩

/-- The state immediately before iteration `k` depends
pointwise only on sample coordinates from iterations strictly before `k`. -/
theorem preBatchState_eq_of_pastSamples_eq
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω ω' : Ω)
    (hsample : ∀ t < k, ∀ i < max (B : ℕ) b,
      run.sample t i ω = run.sample t i ω') :
    run.point k ω = run.point k ω' ∧
      run.point (k - 1) ω = run.point (k - 1) ω' ∧
      run.multiplier k ω = run.multiplier k ω' ∧
      (k = 0 ∨
        SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω =
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω') := by
  cases k with
  | zero =>
      -- Before the first batch every state component is the fixed initialization.
      exact ⟨by rw [run.point_zero, run.point_zero],
        by rw [run.point_zero, run.point_zero],
        by rw [run.multiplier_zero, run.multiplier_zero], Or.inl rfl⟩
  | succ k =>
      -- The finite-history congruence at `k` supplies the state entering `k + 1`.
      have hsampleThrough : ∀ t ≤ k, ∀ i < max (B : ℕ) b,
          run.sample t i ω = run.sample t i ω' := by
        intro t ht i hi
        exact hsample t (by omega) i hi
      obtain ⟨hraw, hpointPrevious, hmultiplierPrevious, hstepPrevious,
        hpoint, hmultiplier⟩ := state_eq_of_usedSamples_eq run k ω ω' hsampleThrough
      exact ⟨hpoint, by simpa using hpointPrevious, hmultiplier,
        Or.inr (by simpa using hraw)⟩

/-- The finite rectangle of sample coordinates strictly
before iteration `k`. -/
private def pastSampleIndices (k width : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range k ×ˢ Finset.range width

/-- The finite rectangle forming a batch at iteration `k`. -/
private def currentSampleIndices (k width : ℕ) : Finset (ℕ × ℕ) :=
  ({k} : Finset ℕ) ×ˢ Finset.range width

/-- Coordinates strictly before iteration `k` are
disjoint from every coordinate in the batch at iteration `k`. -/
private lemma pastSampleIndices_disjoint_currentSampleIndices
    (k pastWidth currentWidth : ℕ) :
    Disjoint (pastSampleIndices k pastWidth)
      (currentSampleIndices k currentWidth) := by
  -- Membership in the past rectangle gives a first coordinate below `k`,
  -- whereas membership in the current rectangle fixes that coordinate to `k`.
  rw [Finset.disjoint_left]
  rintro ⟨t, i⟩ hkiPast hkiCurrent
  have htPast : t ∈ Finset.range k := by
    exact (Finset.mem_product.mp (by simpa only [pastSampleIndices] using hkiPast)).1
  have htCurrent : t ∈ ({k} : Finset ℕ) := by
    exact (Finset.mem_product.mp
      (by simpa only [currentSampleIndices] using hkiCurrent)).1
  have htLt : t < k := Finset.mem_range.mp htPast
  have htEq : t = k := Finset.mem_singleton.mp htCurrent
  omega

/-- The finite tuple of all samples strictly before
iteration `k`. -/
private def pastSampleTuple
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    Ω → ((ki : pastSampleIndices k (max (B : ℕ) b)) → Ξ) :=
  fun ω ki ↦ run.sample ki.1.1 ki.1.2 ω

/-- The points, multiplier, and preceding raw estimate
that are fixed before the fresh batch at iteration `k`. -/
private noncomputable def preBatchState
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  fun ω ↦
    (run.point k ω, run.point (k - 1) ω, run.multiplier k ω,
      if k = 0 then 0 else
        SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω)

/-- The finite past-sample tuple is almost everywhere
measurable. -/
private lemma aemeasurable_pastSampleTuple
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    AEMeasurable (pastSampleTuple run k) P := by
  -- Coordinatewise sample measurability gives measurability of the finite tuple.
  exact AEMeasurable.of_eval
    (fun ki ↦ (run.hasLaw_sample ki.1.1 ki.1.2).aemeasurable)

/-- The state entering a fresh batch is almost everywhere
measurable. -/
private lemma aemeasurable_preBatchState
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    AEMeasurable (preBatchState run k) P := by
  have hpreviousRaw : AEMeasurable
      (fun ω ↦ if k = 0 then 0 else
        SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω) P := by
    by_cases hk : k = 0
    · simp only [hk, ite_true]
      exact aemeasurable_const
    · simp only [hk, ite_false]
      exact run.aemeasurable_rawEstimate (k - 1)
  -- Assemble the four measurable components without unfolding the recursion.
  unfold preBatchState
  exact (run.aemeasurable_point k).prodMk
    ((run.aemeasurable_point (k - 1)).prodMk
      ((run.aemeasurable_multiplier k).prodMk hpreviousRaw))

/-- The pre-batch state is constant on fibers of the
finite past-sample tuple. -/
private lemma preBatchState_factorsThroughPastSamples
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    (preBatchState run k).FactorsThrough (pastSampleTuple run k) := by
  intro ω ω' htuple
  have hsample : ∀ t < k, ∀ i < max (B : ℕ) b,
      run.sample t i ω = run.sample t i ω' := by
    intro t ht i hi
    have hmem : (t, i) ∈ pastSampleIndices k (max (B : ℕ) b) := by
      simp only [pastSampleIndices, Finset.mem_product, Finset.mem_range]
      exact ⟨ht, hi⟩
    have hcoordinate := congrFun htuple
      (⟨(t, i), hmem⟩ : pastSampleIndices k (max (B : ℕ) b))
    simpa only [pastSampleTuple] using hcoordinate
  obtain ⟨hpoint, hpointPrevious, hmultiplier, hrawPrevious⟩ :=
    preBatchState_eq_of_pastSamples_eq run k ω ω' hsample
  have hraw :
      (if k = 0 then 0 else
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω) =
        if k = 0 then 0 else
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω' := by
    by_cases hk : k = 0
    · simp only [hk, ite_true]
    · simp only [hk, ite_false]
      exact hrawPrevious.resolve_left hk
  -- The causal congruence identifies every component of the packaged state.
  simp only [preBatchState]
  rw [hpoint, hpointPrevious, hmultiplier, hraw]

/-- A canonical set-theoretic factor of the pre-batch
state through the finite past-sample tuple. -/
private noncomputable def preBatchStateFactor
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    (((ki : pastSampleIndices k (max (B : ℕ) b)) → Ξ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  Function.extend (pastSampleTuple run k) (preBatchState run k)
    (fun _ ↦ (x₀, x₀, multiplier₀, 0))

/-- The canonical factor reconstructs the pre-batch
state on every sample path. -/
private lemma preBatchStateFactor_comp_pastSampleTuple
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) :
    preBatchState run k = preBatchStateFactor run k ∘ pastSampleTuple run k := by
  -- Fiberwise causality is exactly the specification of `Function.extend`.
  funext ω
  symm
  simpa only [preBatchStateFactor, Function.comp_apply] using
    (preBatchState_factorsThroughPastSamples run k).extend_apply
      (fun _ ↦ (x₀, x₀, multiplier₀, 0)) ω

/-- The tuple of all samples in the finite past is
independent of the tuple forming a fresh batch at iteration `k`. -/
private lemma indepFun_pastSamples_freshBatch
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k width : ℕ) :
    ProbabilityTheory.IndepFun
      (fun ω (ki : pastSampleIndices k (max (B : ℕ) b)) ↦
        run.sample ki.1.1 ki.1.2 ω)
      (fun ω (ki : currentSampleIndices k width) ↦
        run.sample ki.1.1 ki.1.2 ω) P := by
  -- Mutual independence specializes to the two disjoint finite rectangles.
  exact run.independent_sample.indepFun_finset₀
    (pastSampleIndices k (max (B : ℕ) b))
    (currentSampleIndices k width)
    (pastSampleIndices_disjoint_currentSampleIndices k (max (B : ℕ) b) width)
    (fun ki ↦ (run.hasLaw_sample ki.1 ki.2).aemeasurable)

/-- An almost-everywhere measurable factor of a state
through the finite past is independent of the fresh batch. -/
private lemma indepFun_of_factorsThroughPastSamples
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k width : ℕ) {Z : Type w} [MeasurableSpace Z]
    (state : Ω → Z)
    (factor : ((ki : pastSampleIndices k (max (B : ℕ) b)) → Ξ) → Z)
    (hfactor : AEMeasurable factor
      (P.map (fun ω (ki : pastSampleIndices k (max (B : ℕ) b)) ↦
        run.sample ki.1.1 ki.1.2 ω)))
    (hstate : state =ᵐ[P]
      factor ∘ (fun ω (ki : pastSampleIndices k (max (B : ℕ) b)) ↦
        run.sample ki.1.1 ki.1.2 ω)) :
    ProbabilityTheory.IndepFun state
      (fun ω (ki : currentSampleIndices k width) ↦
        run.sample ki.1.1 ki.1.2 ω) P := by
  have hpast : AEMeasurable
      (fun ω (ki : pastSampleIndices k (max (B : ℕ) b)) ↦
        run.sample ki.1.1 ki.1.2 ω) P := by
    exact AEMeasurable.of_eval
      (fun ki ↦ (run.hasLaw_sample ki.1.1 ki.1.2).aemeasurable)
  have hcurrent : AEMeasurable
      (fun ω (ki : currentSampleIndices k width) ↦
        run.sample ki.1.1 ki.1.2 ω) P := by
    exact AEMeasurable.of_eval
      (fun ki ↦ (run.hasLaw_sample ki.1.1 ki.1.2).aemeasurable)
  have hidentity : AEMeasurable
      (id : ((ki : currentSampleIndices k width) → Ξ) →
        ((ki : currentSampleIndices k width) → Ξ))
      (P.map (fun ω (ki : currentSampleIndices k width) ↦
        run.sample ki.1.1 ki.1.2 ω)) := aemeasurable_id
  have hindependent := (indepFun_pastSamples_freshBatch run k width).comp₀
    hpast hcurrent hfactor hidentity
  have hcurrentIdentity :
      id ∘ (fun ω (ki : currentSampleIndices k width) ↦
        run.sample ki.1.1 ki.1.2 ω) =ᵐ[P]
      (fun ω (ki : currentSampleIndices k width) ↦
        run.sample ki.1.1 ki.1.2 ω) := Filter.EventuallyEq.rfl
  -- Replace the factored spelling by the original state using its a.e. identity.
  exact hindependent.congr hstate.symm hcurrentIdentity

/-- The packaged state before iteration `k` is
independent of the fresh batch once its canonical finite-past factor is
almost everywhere measurable for the law of the past tuple. -/
private lemma indepFun_preBatchState_freshBatch
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (k width : ℕ)
    (hfactor : AEMeasurable (preBatchStateFactor run k)
      (P.map (pastSampleTuple run k))) :
    ProbabilityTheory.IndepFun (preBatchState run k)
      (fun ω (ki : currentSampleIndices k width) ↦
        run.sample ki.1.1 ki.1.2 ω) P := by
  -- The pointwise factor specification supplies the a.e. composition required
  -- by the generic independence transport lemma.
  apply indepFun_of_factorsThroughPastSamples run k width
    (preBatchState run k) (preBatchStateFactor run k) hfactor
  have htuple :
      (fun ω (ki : pastSampleIndices k (max (B : ℕ) b)) ↦
        run.sample ki.1.1 ki.1.2 ω) = pastSampleTuple run k := rfl
  rw [htuple]
  exact Filter.Eventually.of_forall fun ω ↦
    congrFun (preBatchStateFactor_comp_pastSampleTuple run k) ω

/-- Subtracting a constant inside a positive-size batch
average is the same as subtracting it from the average. -/
private lemma batchAverage_sub
    (batch : ℕ+) (value : ℕ → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) :
    (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, (value i - a) =
      (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, value i - a := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
  have hbatch : (batch : ℝ) ≠ 0 := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, inv_mul_cancel₀ hbatch, one_smul]

/-- The mean square of the unprojected SPIDER estimation error. -/
private noncomputable def rawGradientErrorMeanSquare
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b) (k : ℕ) : ℝ :=
  ∫ ω, ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k ω -
    gradient f (run.point k ω)‖ ^ 2 ∂P

/-- Radial clipping cannot increase the mean-square
gradient error when the raw squared error is integrable. -/
private lemma gradientErrorMeanSquare_le_rawGradientErrorMeanSquare
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K k : ℕ) (h_region : run.PointsInRegion K) (hk : k < K)
    (hraw : Integrable (fun ω ↦
      ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k ω -
        gradient f (run.point k ω)‖ ^ 2) P) :
    run.gradientErrorMeanSquare k ≤ run.rawGradientErrorMeanSquare k := by
  -- The true gradient lies in the clipping ball at every point in the prefix.
  have hpointwise (ω : Ω) :
      ‖run.gradientError k ω‖ ^ 2 ≤
        ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k ω -
          gradient f (run.point k ω)‖ ^ 2 := by
    rw [run.gradientError_apply, run.gradientEstimate_apply, SPIDER.estimate_apply]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (SPIDER.norm_clip_sub_le h.gradientBound _ _
        (h.norm_gradient_le _ ((run.pointsInRegion_iff K).mp h_region k hk ω))) 2
  -- Monotonicity of the integral now transfers the pointwise projection estimate.
  rw [run.gradientErrorMeanSquare_def, rawGradientErrorMeanSquare]
  exact integral_mono_of_nonneg (ae_of_all P (fun ω ↦ sq_nonneg _)) hraw
    (ae_of_all P hpointwise)

/-- One SPIDER iteration is either a fresh variance
reset or adds one centered mean-square-Lipschitz innovation to the preceding
raw gradient error. -/
private lemma rawGradientErrorMeanSquare_refreshOrUpdate
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K k : ℕ) (h_region : run.PointsInRegion K)
    (h_freshBatches : run.HasFreshBatches K)
    (h_step_integrable : ∀ j < K,
      Integrable (fun ω ↦ ‖run.step j ω‖ ^ 2) P)
    (hprevious_integrable : k % Q ≠ 0 →
      Integrable (fun ω ↦
        ‖SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω -
          gradient f (run.point (k - 1) ω)‖ ^ 2) P)
    (hk : k < K) :
    Integrable (fun ω ↦
      ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k ω -
        gradient f (run.point k ω)‖ ^ 2) P ∧
      ((k % Q = 0 →
          run.rawGradientErrorMeanSquare k ≤
            (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ)) ∧
        (k % Q ≠ 0 →
          run.rawGradientErrorMeanSquare k ≤
            run.rawGradientErrorMeanSquare (k - 1) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                run.stepMeanSquare (k - 1))) := by
  classical
  let state := preBatchState run k
  let freshBatch : Ω → (ℕ → Ξ) := fun ω i ↦ run.sample k i ω
  have hstate : AEMeasurable state P := by
    simpa only [state] using aemeasurable_preBatchState run k
  have hfreshBatch : AEMeasurable freshBatch P := by
    exact AEMeasurable.of_eval
      (fun i ↦ (run.hasLaw_sample k i).aemeasurable)
  have hindependent : ProbabilityTheory.IndepFun state freshBatch P := by
    dsimp only [state, freshBatch]
    unfold preBatchState
    exact (run.hasFreshBatches_iff K).mp h_freshBatches k hk
  have hbatchIndependent : ProbabilityTheory.iIndepFun (run.sample k) P := by
    have hinjective : Function.Injective (fun i : ℕ ↦ (k, i)) := by
      intro i j hij
      exact congrArg Prod.snd hij
    simpa only using run.independent_sample.precomp hinjective
  by_cases hrefresh : k % Q = 0
  · let φ :
        ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
          (ℕ → Ξ)) → ℝ := fun z ↦
        if z.1.1 ∈ h.region then
          ‖(B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
            (oracle.sampleGradient z.1.1 (z.2 i) -
              h.objectiveGradientExtension z.1.1)‖ ^ 2
        else 0
    let C :
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun _ ↦ (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ)
    have hφ : Measurable φ := by
      unfold φ
      apply Measurable.ite
      · exact h.isOpen_region.measurableSet.preimage
          (measurable_fst.comp measurable_fst)
      · have hsampled (i : ℕ) : Measurable (fun z :
            ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
                EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
              (ℕ → Ξ)) ↦
              oracle.sampleGradient z.1.1 (z.2 i)) := by
          exact oracle.measurable_sampleGradient.comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_pi_apply i |>.comp measurable_snd))
        have hgradient : Measurable (fun z :
            ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
                EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
              (ℕ → Ξ)) ↦ h.objectiveGradientExtension z.1.1) :=
          h.measurable_objectiveGradientExtension.comp
            (measurable_fst.comp measurable_fst)
        have hsum : Measurable (fun z :
            ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
                EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
              (ℕ → Ξ)) ↦
              ∑ i ∈ Finset.range B,
                (oracle.sampleGradient z.1.1 (z.2 i) -
                  h.objectiveGradientExtension z.1.1)) := by
          exact Finset.measurable_sum _ fun i _ ↦ (hsampled i).sub hgradient
        exact (hsum.const_smul ((B : ℝ)⁻¹)).norm.pow_const 2
      · fun_prop
    have hsection : ∀ s, Integrable (fun d ↦ φ (s, d)) (P.map freshBatch) := by
      intro s
      have hsectionMeasurable : Measurable (fun d ↦ φ (s, d)) :=
        hφ.comp (measurable_const.prodMk measurable_id)
      by_cases hs : s.1 ∈ h.region
      · have hfixed := SPIDER.refreshBatchMeanSquare_le
          (oracle := oracle) s.1 hs (run.sample k) B
          (run.hasLaw_sample k) hbatchIndependent
        refine (integrable_map_measure hsectionMeasurable.aestronglyMeasurable
          hfreshBatch).2 ?_
        simpa only [Function.comp_def, freshBatch, φ, ite_eq_left hs,
          h.objectiveGradientExtension_eq hs] using hfixed.1
      · have hzero : Integrable (fun _ω : Ω ↦ (0 : ℝ)) P := integrable_const _
        refine (integrable_map_measure hsectionMeasurable.aestronglyMeasurable
          hfreshBatch).2 ?_
        simpa only [Function.comp_def, φ, ite_eq_right hs] using hzero
    have hbound : ∀ s,
        (∫ d, φ (s, d) ∂P.map freshBatch) ≤ C s := by
      intro s
      have hsectionMeasurable : Measurable (fun d ↦ φ (s, d)) :=
        hφ.comp (measurable_const.prodMk measurable_id)
      rw [integral_map hfreshBatch hsectionMeasurable.aestronglyMeasurable]
      by_cases hs : s.1 ∈ h.region
      · have hfixed := SPIDER.refreshBatchMeanSquare_le
          (oracle := oracle) s.1 hs (run.sample k) B
          (run.hasLaw_sample k) hbatchIndependent
        simpa only [Function.comp_apply, φ, C, ite_eq_left hs,
          h.objectiveGradientExtension_eq hs] using hfixed.2
      · simp only [φ, C, ite_eq_right hs, integral_zero]
        positivity
    have hpair := ProbabilityTheory.IndepFun.integrable_comp_pair_and_integral_le state freshBatch φ C
      hindependent hstate hfreshBatch hφ.aemeasurable
      (fun z ↦ by unfold φ; split <;> positivity)
      (Filter.Eventually.of_forall hsection) (integrable_const _)
      (Filter.Eventually.of_forall hbound)
    have hidentify ( ω : Ω) :
        φ (state ω, freshBatch ω) =
          ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k ω -
            gradient f (run.point k ω)‖ ^ 2 := by
      have hx : run.point k ω ∈ h.region :=
        (run.pointsInRegion_iff K).mp h_region k hk ω
      simp only [φ, state, freshBatch, preBatchState, hx, ite_eq_left,
        h.objectiveGradientExtension_eq hx]
      rw [SPIDER.rawEstimate_of_refresh oracle run.point run.sample Q B b k ω hrefresh,
        batchAverage_sub]
    have hintegrable : Integrable (fun ω ↦
        ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k ω -
          gradient f (run.point k ω)‖ ^ 2) P :=
      hpair.1.congr (Filter.Eventually.of_forall hidentify)
    have hrefreshBound : run.rawGradientErrorMeanSquare k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
      rw [rawGradientErrorMeanSquare,
        ← integral_congr_ae (Filter.Eventually.of_forall hidentify)]
      calc
        (∫ ω, φ (state ω, freshBatch ω) ∂P) ≤
            ∫ s, C s ∂P.map state := hpair.2
        _ = (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
          rw [integral_const, Measure.real,
            Measure.map_apply_of_aemeasurable hstate MeasurableSet.univ]
          simp only [Set.preimage_univ, measure_univ,
            ENNReal.toReal_one, one_smul]
    exact ⟨hintegrable, ⟨fun _ ↦ hrefreshBound, fun hupdate ↦ (hupdate hrefresh).elim⟩⟩
  · have hkPositive : 0 < k := by
      exact Nat.pos_of_ne_zero fun hkZero ↦ hrefresh (by simp only [hkZero, Nat.zero_mod])
    have hkPredSucc : k - 1 + 1 = k := by omega
    have hkPredLt : k - 1 < K := by
      omega
    let φ :
        ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
          (ℕ → Ξ)) → ℝ := fun z ↦
      if z.1.1 ∈ h.region ∧ z.1.2.1 ∈ h.region then
        ‖(z.1.2.2.2 - h.objectiveGradientExtension z.1.2.1) +
          (b : ℝ)⁻¹ • ∑ i ∈ Finset.range b,
            ((oracle.sampleGradient z.1.1 (z.2 i) -
                oracle.sampleGradient z.1.2.1 (z.2 i)) -
              (h.objectiveGradientExtension z.1.1 -
                h.objectiveGradientExtension z.1.2.1))‖ ^ 2
      else 0
    let C :
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun s ↦ ‖s.2.2.2 - h.objectiveGradientExtension s.2.1‖ ^ 2 +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          ‖s.1 - s.2.1‖ ^ 2
    have hxMeasurable : Measurable (fun z :
        ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
          (ℕ → Ξ)) ↦ z.1.1) := measurable_fst.comp measurable_fst
    have hyMeasurable : Measurable (fun z :
        ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
          (ℕ → Ξ)) ↦ z.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hgradientX : Measurable (fun z :
        ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
          (ℕ → Ξ)) ↦ h.objectiveGradientExtension z.1.1) :=
      h.measurable_objectiveGradientExtension.comp hxMeasurable
    have hgradientY : Measurable (fun z :
        ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
          (ℕ → Ξ)) ↦ h.objectiveGradientExtension z.1.2.1) :=
      h.measurable_objectiveGradientExtension.comp hyMeasurable
    have hφ : Measurable φ := by
      unfold φ
      apply Measurable.ite
      · exact (h.isOpen_region.measurableSet.preimage hxMeasurable).inter
          (h.isOpen_region.measurableSet.preimage hyMeasurable)
      · have hsampledX (i : ℕ) : Measurable (fun z :
            ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
                EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
              (ℕ → Ξ)) ↦ oracle.sampleGradient z.1.1 (z.2 i)) :=
          oracle.measurable_sampleGradient.comp
            (hxMeasurable.prodMk (measurable_pi_apply i |>.comp measurable_snd))
        have hsampledY (i : ℕ) : Measurable (fun z :
            ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
                EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
              (ℕ → Ξ)) ↦ oracle.sampleGradient z.1.2.1 (z.2 i)) :=
          oracle.measurable_sampleGradient.comp
            (hyMeasurable.prodMk (measurable_pi_apply i |>.comp measurable_snd))
        have hsum : Measurable (fun z :
            ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
                EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
              (ℕ → Ξ)) ↦
              ∑ i ∈ Finset.range b,
                ((oracle.sampleGradient z.1.1 (z.2 i) -
                    oracle.sampleGradient z.1.2.1 (z.2 i)) -
                  (h.objectiveGradientExtension z.1.1 -
                    h.objectiveGradientExtension z.1.2.1))) := by
          exact Finset.measurable_sum _ fun i _ ↦
            ((hsampledX i).sub (hsampledY i)).sub (hgradientX.sub hgradientY)
        have hprevious : Measurable (fun z :
            ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
                EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ×
              (ℕ → Ξ)) ↦ z.1.2.2.2) := by fun_prop
        exact ((hprevious.sub hgradientY).add
          (hsum.const_smul ((b : ℝ)⁻¹))).norm.pow_const 2
      · fun_prop
    have hC : Measurable C := by
      unfold C
      have hxState : Measurable (fun s :
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦ s.1) :=
        measurable_fst
      have hyState : Measurable (fun s :
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦ s.2.1) :=
        measurable_fst.comp measurable_snd
      have hgradientState : Measurable (fun s :
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
          h.objectiveGradientExtension s.2.1) :=
        h.measurable_objectiveGradientExtension.comp hyState
      have hpreviousState : Measurable (fun s :
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦ s.2.2.2) := by
        fun_prop
      exact ((hpreviousState.sub hgradientState).norm.pow_const 2).add
        (((hxState.sub hyState).norm.pow_const 2).const_mul
          ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)))
    have hsection : ∀ s, Integrable (fun d ↦ φ (s, d)) (P.map freshBatch) := by
      intro s
      have hsectionMeasurable : Measurable (fun d ↦ φ (s, d)) :=
        hφ.comp (measurable_const.prodMk measurable_id)
      by_cases hs : s.1 ∈ h.region ∧ s.2.1 ∈ h.region
      · have hfixed := SPIDER.updateBatchMeanSquare_le
          (oracle := oracle) s.1 hs.1 s.2.1 hs.2
          (s.2.2.2 - h.objectiveGradientExtension s.2.1) (run.sample k) b
          (run.hasLaw_sample k) hbatchIndependent
        refine (integrable_map_measure hsectionMeasurable.aestronglyMeasurable
          hfreshBatch).2 ?_
        simpa only [Function.comp_def, freshBatch, φ, ite_eq_left hs,
          h.objectiveGradientExtension_eq hs.1,
          h.objectiveGradientExtension_eq hs.2] using hfixed.1
      · have hzero : Integrable (fun _ω : Ω ↦ (0 : ℝ)) P := integrable_const _
        refine (integrable_map_measure hsectionMeasurable.aestronglyMeasurable
          hfreshBatch).2 ?_
        simpa only [Function.comp_def, φ, ite_eq_right hs] using hzero
    have hbound : ∀ s, (∫ d, φ (s, d) ∂P.map freshBatch) ≤ C s := by
      intro s
      have hsectionMeasurable : Measurable (fun d ↦ φ (s, d)) :=
        hφ.comp (measurable_const.prodMk measurable_id)
      rw [integral_map hfreshBatch hsectionMeasurable.aestronglyMeasurable]
      by_cases hs : s.1 ∈ h.region ∧ s.2.1 ∈ h.region
      · have hfixed := SPIDER.updateBatchMeanSquare_le
          (oracle := oracle) s.1 hs.1 s.2.1 hs.2
          (s.2.2.2 - h.objectiveGradientExtension s.2.1) (run.sample k) b
          (run.hasLaw_sample k) hbatchIndependent
        simpa only [Function.comp_apply, freshBatch, φ, C, ite_eq_left hs,
          h.objectiveGradientExtension_eq hs.1,
          h.objectiveGradientExtension_eq hs.2] using hfixed.2
      · simp only [φ, ite_eq_right hs, integral_zero]
        unfold C
        positivity
    have hprevious := hprevious_integrable hrefresh
    have hstep := h_step_integrable (k - 1) hkPredLt
    have hpointSucc (ω : Ω) :
        run.point k ω = run.point (k - 1) ω + run.step (k - 1) ω := by
      simpa only [hkPredSucc] using run.point_succ (k - 1) ω
    have hCidentify (ω : Ω) : C (state ω) =
        ‖SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω -
          gradient f (run.point (k - 1) ω)‖ ^ 2 +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          ‖run.step (k - 1) ω‖ ^ 2 := by
      have hy : run.point (k - 1) ω ∈ h.region :=
        (run.pointsInRegion_iff K).mp h_region (k - 1) hkPredLt ω
      simp only [C, state, preBatchState, ne_of_gt hkPositive, ite_false,
        hpointSucc, add_sub_cancel_left, h.objectiveGradientExtension_eq hy]
    have hcoefficientStep : Integrable (fun ω ↦
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          ‖run.step (k - 1) ω‖ ^ 2) P :=
      hstep.const_mul ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))
    have hCcomp : Integrable (fun ω ↦ C (state ω)) P := by
      exact (hprevious.add hcoefficientStep).congr
        (Filter.Eventually.of_forall fun ω ↦ (hCidentify ω).symm)
    have hCmap : Integrable C (P.map state) :=
      (integrable_map_measure hC.aestronglyMeasurable hstate).2 hCcomp
    have hpair := ProbabilityTheory.IndepFun.integrable_comp_pair_and_integral_le state freshBatch φ C
      hindependent hstate hfreshBatch hφ.aemeasurable
      (fun z ↦ by unfold φ; split <;> positivity)
      (Filter.Eventually.of_forall hsection) hCmap
      (Filter.Eventually.of_forall hbound)
    have hidentify (ω : Ω) :
        φ (state ω, freshBatch ω) =
          ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k ω -
            gradient f (run.point k ω)‖ ^ 2 := by
      have hx : run.point k ω ∈ h.region :=
        (run.pointsInRegion_iff K).mp h_region k hk ω
      have hy : run.point (k - 1) ω ∈ h.region :=
        (run.pointsInRegion_iff K).mp h_region (k - 1) hkPredLt ω
      have hnonrefreshPred : (k - 1 + 1) % Q ≠ 0 := by
        simpa only [hkPredSucc] using hrefresh
      simp only [φ, state, freshBatch, preBatchState, ne_of_gt hkPositive, ite_false,
        hx, hy, and_self, ite_eq_left, h.objectiveGradientExtension_eq hx,
        h.objectiveGradientExtension_eq hy]
      rw [← hkPredSucc,
        SPIDER.rawEstimate_of_update oracle run.point run.sample Q B b (k - 1) ω
          hnonrefreshPred,
        batchAverage_sub]
      simp only [hkPredSucc]
      apply congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      module
    have hintegrable : Integrable (fun ω ↦
        ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k ω -
          gradient f (run.point k ω)‖ ^ 2) P :=
      hpair.1.congr (Filter.Eventually.of_forall hidentify)
    have hupdateBound : run.rawGradientErrorMeanSquare k ≤
        run.rawGradientErrorMeanSquare (k - 1) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            run.stepMeanSquare (k - 1) := by
      rw [rawGradientErrorMeanSquare,
        ← integral_congr_ae (Filter.Eventually.of_forall hidentify)]
      calc
        (∫ ω, φ (state ω, freshBatch ω) ∂P) ≤
            ∫ s, C s ∂P.map state := hpair.2
        _ = ∫ ω, C (state ω) ∂P :=
          integral_map hstate hC.aestronglyMeasurable
        _ = ∫ ω,
            (‖SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) ω -
                gradient f (run.point (k - 1) ω)‖ ^ 2 +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                ‖run.step (k - 1) ω‖ ^ 2) ∂P := by
          exact integral_congr_ae (Filter.Eventually.of_forall hCidentify)
        _ = run.rawGradientErrorMeanSquare (k - 1) +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              run.stepMeanSquare (k - 1) := by
          rw [integral_add hprevious hcoefficientStep, integral_const_mul]
          rfl
    exact ⟨hintegrable, ⟨fun hzero ↦ (hrefresh hzero).elim,
      fun _ ↦ hupdateBound⟩⟩

/-- The raw SPIDER error accumulates only the update
variance since the most recent refresh. -/
private lemma rawGradientErrorMeanSquare_le_lastRefresh
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K k : ℕ) (h_region : run.PointsInRegion K)
    (h_freshBatches : run.HasFreshBatches K)
    (h_step_integrable : ∀ j < K,
      Integrable (fun ω ↦ ‖run.step j ω‖ ^ 2) P)
    (hk : k < K) :
    Integrable (fun ω ↦
      ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k ω -
        gradient f (run.point k ω)‖ ^ 2) P ∧
      run.rawGradientErrorMeanSquare k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k, run.stepMeanSquare j := by
  -- Strong induction iterates the one-step estimate only within the current
  -- block, resetting the accumulated term at refresh indices.
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hrefresh : k % Q = 0
      · have hone := rawGradientErrorMeanSquare_refreshOrUpdate run K k h_region
          h_freshBatches h_step_integrable (fun hupdate ↦ (hupdate hrefresh).elim) hk
        refine ⟨hone.1, ?_⟩
        simpa only [hrefresh, Nat.sub_zero, Finset.Ico_self, Finset.sum_empty,
          mul_zero, add_zero] using hone.2.1 hrefresh
      · have hkPositive : 0 < k := by
          exact Nat.pos_of_ne_zero fun hkZero ↦ hrefresh (by simp only [hkZero, Nat.zero_mod])
        have hkPredSucc : k - 1 + 1 = k := by omega
        have hprevious := ih (k - 1) (by omega) (by omega)
        have hone := rawGradientErrorMeanSquare_refreshOrUpdate run K k h_region
          h_freshBatches h_step_integrable (fun _ ↦ hprevious.1) hk
        refine ⟨hone.1, ?_⟩
        have hQGtOne : 1 < (Q : ℕ) := by
          have hQPositive : 0 < (Q : ℕ) := Q.pos
          by_contra hnot
          have hQeq : (Q : ℕ) = 1 := by omega
          exact hrefresh (by rw [hQeq, Nat.mod_one])
        have hmodSucc :
            k % Q = ((k - 1) % Q + 1) % Q := by
          conv_lhs => rw [← hkPredSucc]
          rw [Nat.add_mod, Nat.mod_eq_of_lt hQGtOne]
        have hpreviousRemainderSucc : (k - 1) % Q + 1 < Q := by
          have hpreviousModLt : (k - 1) % Q < Q := Nat.mod_lt (k - 1) Q.pos
          by_contra hnot
          have heq : (k - 1) % Q + 1 = Q := by omega
          apply hrefresh
          rw [hmodSucc, heq, Nat.mod_self]
        have hkModSucc : k % Q = (k - 1) % Q + 1 := by
          rw [hmodSucc, Nat.mod_eq_of_lt hpreviousRemainderSucc]
        have hblockStart :
            k - k % Q = (k - 1) - (k - 1) % Q := by
          omega
        have hstart_le : k - k % Q ≤ k - 1 := by
          have hkModPositive : 0 < k % Q := Nat.pos_of_ne_zero hrefresh
          omega
        have hblockSum :
            (∑ j ∈ Finset.Ico (k - k % Q) k, run.stepMeanSquare j) =
              (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                run.stepMeanSquare j) + run.stepMeanSquare (k - 1) := by
          calc
            (∑ j ∈ Finset.Ico (k - k % Q) k, run.stepMeanSquare j) =
                ∑ j ∈ Finset.Ico (k - k % Q) ((k - 1) + 1),
                  run.stepMeanSquare j := by rw [hkPredSucc]
            _ = (∑ j ∈ Finset.Ico (k - k % Q) (k - 1),
                  run.stepMeanSquare j) + run.stepMeanSquare (k - 1) :=
              Finset.sum_Ico_succ_top hstart_le run.stepMeanSquare
            _ = (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                  run.stepMeanSquare j) + run.stepMeanSquare (k - 1) := by
              rw [hblockStart]
        calc
          run.rawGradientErrorMeanSquare k ≤
              run.rawGradientErrorMeanSquare (k - 1) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  run.stepMeanSquare (k - 1) := hone.2.2 hrefresh
          _ ≤ ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                    run.stepMeanSquare j) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                run.stepMeanSquare (k - 1) := by
            exact add_le_add hprevious.2 le_rfl
          _ = (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico (k - k % Q) k, run.stepMeanSquare j := by
            rw [hblockSum]
            ring

/-- On a prefix with pointwise region membership and integrable squared steps, the sum of
projected SPIDER error mean squares is bounded by the refresh variance term plus a
multiple of the sum of step mean squares. -/
theorem accumulatedGradientErrorMeanSquare_le_of_pointsInRegion
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) (h_region : run.PointsInRegion K)
    (h_step_integrable : run.HasIntegrableStepSquares K) :
    ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
      K * oracle.noiseLevel ^ 2 / B +
        (Q * oracle.meanSquareLipschitz ^ 2 / b) *
          ∑ k ∈ Finset.range K, run.stepMeanSquare k := by
  classical
  have hrawBound (k : ℕ) (hk : k < K) :
      run.gradientErrorMeanSquare k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k, run.stepMeanSquare j := by
    have hraw := rawGradientErrorMeanSquare_le_lastRefresh run K k h_region
      (hasFreshBatches run K) h_step_integrable hk
    exact (gradientErrorMeanSquare_le_rawGradientErrorMeanSquare run K k h_region hk
      hraw.1).trans hraw.2
  -- The generic block count applies because each step mean square is nonnegative.
  have hblockCount := Finset.sum_blockPrefixes_le run.stepMeanSquare
    (stepMeanSquare_nonneg run)
    Q K Q.pos
  have hcoefficientNonnegative :
      0 ≤ (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) := by
    positivity
  -- Sum the pointwise last-refresh bounds and then count each step at most `Q` times.
  calc
    ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        ∑ k ∈ Finset.range K,
          ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              ∑ j ∈ Finset.Ico (k - k % Q) k,
                run.stepMeanSquare j) := by
      exact Finset.sum_le_sum fun k hk ↦ hrawBound k (Finset.mem_range.mp hk)
    _ = K * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ k ∈ Finset.range K,
              ∑ j ∈ Finset.Ico (k - k % Q) k,
                run.stepMeanSquare j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.mul_sum]
      ring
    _ ≤ K * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ((Q : ℕ) * ∑ k ∈ Finset.range K, run.stepMeanSquare k) := by
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left hblockCount hcoefficientNonnegative) _
    _ = K * oracle.noiseLevel ^ 2 / B +
          (Q * oracle.meanSquareLipschitz ^ 2 / b) *
            ∑ k ∈ Finset.range K, run.stepMeanSquare k := by
      ring

/-- On an almost-surely admissible length-`K` prefix whose squared
steps are integrable, the independent-batch stochastic NR-LALM run satisfies
the accumulated expected squared projected SPIDER gradient-error bound. -/
theorem accumulatedGradientErrorMeanSquare_le
    (run : Trajectory (coeff := coeff) h oracle P x₀ multiplier₀ params Q B b)
    (K : ℕ) (h_admissible : run.IsAEAdmissiblePrefix K)
    (h_step_integrable : run.HasIntegrableStepSquares K) :
    ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
      K * oracle.noiseLevel ^ 2 / B +
        (Q * oracle.meanSquareLipschitz ^ 2 / b) *
          ∑ k ∈ Finset.range K, run.stepMeanSquare k := by
  obtain ⟨run', hrun'_admissible, _hpoint, _hmultiplier, hstep, herror⟩ :=
    h_admissible.exists_pathwiseVersion run K
  have herrorMeanSquare (k : ℕ) :
      run'.gradientErrorMeanSquare k = run.gradientErrorMeanSquare k := by
    rw [run'.gradientErrorMeanSquare_def, run.gradientErrorMeanSquare_def]
    exact integral_congr_ae ((herror k).fun_comp fun e ↦ ‖e‖ ^ 2)
  have hstepMeanSquare (k : ℕ) :
      run'.stepMeanSquare k = run.stepMeanSquare k := by
    rw [run'.stepMeanSquare_def, run.stepMeanSquare_def]
    exact integral_congr_ae ((hstep k).fun_comp fun p ↦ ‖p‖ ^ 2)
  have hstepIntegrable' : run'.HasIntegrableStepSquares K := by
    intro k hk
    exact (h_step_integrable k hk).congr
      ((hstep k).symm.fun_comp (fun p ↦ ‖p‖ ^ 2))
  have hbound := accumulatedGradientErrorMeanSquare_le_of_pointsInRegion run' K
    hrun'_admissible.pointsInRegion hstepIntegrable'
  simpa only [herrorMeanSquare, hstepMeanSquare] using hbound

end LALM.StochasticRun.Trajectory

end
