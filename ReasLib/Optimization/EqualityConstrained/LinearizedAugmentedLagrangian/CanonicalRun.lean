/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticSchedule
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.InfinitePi
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunConstruction
import Mathlib.Tactic.FunProp

/-!
# Canonical stochastic runs of the linearized augmented Lagrangian method

The canonical probability space is the product of copies of the oracle law
indexed by iteration and batch position. The primal point, multiplier, and
previous raw SPIDER estimate are constructed measurably from finite sample
histories. The pre-batch state is independent of the current oracle batch.

For a globally smooth constraint map, the construction gives a stochastic
trajectory whose primal step minimizes the linearized augmented Lagrangian
model. It also realizes the SPIDER batch schedule for any finite horizon.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace NNReal

namespace LALM

universe u

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {Param : Type*} {coeff : PositivePenaltyParameters Param} {params : Param}
variable {Q B b : ℕ+}

/-- The canonical probability space carries one oracle
sample at every iteration and batch coordinate. -/
abbrev CanonicalSampleSpace (Ξ : Type u) := (ℕ × ℕ) → Ξ

/-- The canonical sample-space law is the infinite
product of copies of the oracle law `ν`. -/
@[expose] noncomputable def canonicalProductMeasure (ν : Measure Ξ) :
    Measure (CanonicalSampleSpace Ξ) :=
  Measure.infinitePi (fun _ : ℕ × ℕ ↦ ν)

/-- The canonical product law is a probability
measure. -/
instance canonicalProductMeasure.instIsProbabilityMeasure :
    IsProbabilityMeasure (canonicalProductMeasure ν) := by
  unfold canonicalProductMeasure
  infer_instance

namespace CanonicalRun

/-- Coordinate projection provides the sample used at
iteration `k` and batch position `i`. -/
@[expose] def sample (k i : ℕ) (omega : CanonicalSampleSpace Ξ) : Ξ :=
  omega (k, i)

/-- Every canonical coordinate projection is
measurable. -/
lemma measurable_sample (k i : ℕ) :
    Measurable (sample (Ξ := Ξ) k i) :=
  measurable_pi_apply (k, i)

/-- Every canonical coordinate sample has law `ν`. -/
lemma sample_hasLaw (k i : ℕ) :
    ProbabilityTheory.HasLaw (sample (Ξ := Ξ) k i) ν
      (canonicalProductMeasure ν) := by
  exact MeasurePreserving.hasLaw
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ ν) (k, i))

/-- All canonical coordinate samples are mutually
independent. -/
lemma sample_iIndepFun :
    ProbabilityTheory.iIndepFun
      (fun ki : ℕ × ℕ ↦ sample (Ξ := Ξ) ki.1 ki.2)
      (canonicalProductMeasure ν) := by
  exact ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ × ℕ ↦ ν) (X := fun _ xi ↦ xi)
    (fun _ ↦ measurable_id)

/-- A pre-batch state records the current and previous
points, the current multiplier, and the preceding raw estimate. -/
abbrev PreBatchState :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)

/-- A pre-batch state and a fresh batch determine the
next raw SPIDER estimate. -/
private noncomputable def canonicalRawEstimateAt
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ)
    (point previousPoint previousRaw : EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Ξ) : EuclideanSpace ℝ (Fin n) :=
  if k % Q = 0 then
    (B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
      oracle.sampleGradient point (batch i)
  else
    previousRaw + (b : ℝ)⁻¹ • ∑ i ∈ Finset.range b,
      (oracle.sampleGradient point (batch i) -
        oracle.sampleGradient previousPoint (batch i))

/-- Radial clipping is measurable on the
finite-dimensional gradient space. -/
private lemma measurable_spiderClip (G : ℝ≥0) :
    Measurable (SPIDER.clip G :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  unfold SPIDER.clip
  apply Measurable.ite
  · exact measurableSet_le continuous_norm.measurable measurable_const
  · exact measurable_id
  · exact (measurable_const.div continuous_norm.measurable).smul measurable_id

/-- The raw-estimate transition is measurable in the
pre-batch state and fresh batch. -/
private lemma measurable_canonicalRawEstimateAt
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ) :
    Measurable (fun z : PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
      canonicalRawEstimateAt oracle Q B b k z.1.1 z.1.2.1
        z.1.2.2.2 z.2) := by
  have hpoint : Measurable (fun z :
      PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.1) := by
    fun_prop
  have hpreviousPoint : Measurable (fun z :
      PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.1) := by
    fun_prop
  have hpreviousRaw : Measurable (fun z :
      PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.2.2) := by
    fun_prop
  have hsample (i : ℕ) : Measurable (fun z :
      PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  by_cases hrefresh : k % Q = 0
  · simp only [canonicalRawEstimateAt, ite_eq_left hrefresh]
    exact (Finset.measurable_sum (Finset.range B) fun i _ ↦
      oracle.measurable_sampleGradient.comp
        (hpoint.prodMk (hsample i))).const_smul ((B : ℝ)⁻¹)
  · simp only [canonicalRawEstimateAt, ite_eq_right hrefresh]
    exact hpreviousRaw.add
      ((Finset.measurable_sum (Finset.range b) fun i _ ↦
        (oracle.measurable_sampleGradient.comp
            (hpoint.prodMk (hsample i))).sub
          (oracle.measurable_sampleGradient.comp
            (hpreviousPoint.prodMk (hsample i)))).const_smul ((b : ℝ)⁻¹))

/-- The clipped estimate component is obtained from
the explicit raw-estimate transition. -/
private noncomputable def canonicalClippedEstimateAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ)
    (z : PreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin n) :=
  SPIDER.clip h.gradientBound
    (canonicalRawEstimateAt oracle Q B b k z.1.1 z.1.2.1
      z.1.2.2.2 z.2)

/-- The clipped-estimate component is measurable. -/
private lemma measurable_canonicalClippedEstimateAt (k : ℕ) :
    Measurable (canonicalClippedEstimateAt h oracle Q B b k) := by
  unfold canonicalClippedEstimateAt
  exact (measurable_spiderClip h.gradientBound).comp
    (measurable_canonicalRawEstimateAt oracle Q B b k)

/-- The canonical model input groups the current
point, clipped estimate, and multiplier. -/
private noncomputable def canonicalModelInputAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ)
    (z : PreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (z.1.1, canonicalClippedEstimateAt h oracle Q B b k z,
    z.1.2.2.1)

/-- The grouped canonical model input is measurable. -/
private lemma measurable_canonicalModelInputAt (k : ℕ) :
    Measurable (canonicalModelInputAt h oracle Q B b k) := by
  unfold canonicalModelInputAt
  have hpoint : Measurable (fun z :
      PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.1) := by
    fun_prop
  have hmultiplier : Measurable (fun z :
      PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.2.1) := by
    fun_prop
  exact hpoint.prodMk
    ((measurable_canonicalClippedEstimateAt k).prodMk hmultiplier)

/-- The canonical step applies the measurable model
solver to the grouped pre-batch model input. -/
private noncomputable def canonicalStepAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ) :
    PreBatchState (n := n) (m := m) × (ℕ → Ξ) →
      EuclideanSpace ℝ (Fin n) :=
  (fun input : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
    Run.modelStep c (coeff.penalty params) (coeff.proximal params)
      input.1 input.2.1 input.2.2) ∘
      canonicalModelInputAt h oracle Q B b k

/-- The canonical step is measurable under the
explicit global smoothness hypothesis on `c`. -/
private lemma measurable_canonicalStepAt
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (canonicalStepAt h oracle coeff params Q B b k) := by
  unfold canonicalStepAt
  exact (Run.measurable_modelStep hc (coeff.penalty params) (coeff.proximal params)
    (coeff.rho_pos params) (coeff.beta_pos params)).comp
      (measurable_canonicalModelInputAt k)

/-- The canonical next point adds the model step to
the current point. -/
private noncomputable def canonicalNextPointAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ)
    (z : PreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin n) :=
  z.1.1 + canonicalStepAt h oracle coeff params Q B b k z

/-- The canonical next-point component is measurable. -/
private lemma measurable_canonicalNextPointAt
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (canonicalNextPointAt h oracle coeff params Q B b k) := by
  unfold canonicalNextPointAt
  have hpoint : Measurable (fun z :
      PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.1) := by
    fun_prop
  exact hpoint.add (measurable_canonicalStepAt hc k)

/-- The canonical next multiplier performs the LALM
dual update at the new point. -/
private noncomputable def canonicalNextMultiplierAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ)
    (z : PreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin m) :=
  z.1.2.2.1 + (coeff.penalty params) •
    c (canonicalNextPointAt h oracle coeff params Q B b k z)

/-- The canonical next-multiplier component is
measurable under the explicit global smoothness hypothesis on `c`. -/
private lemma measurable_canonicalNextMultiplierAt
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (canonicalNextMultiplierAt h oracle coeff params Q B b k) := by
  unfold canonicalNextMultiplierAt
  have hmultiplier : Measurable (fun z :
      PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.2.1) := by
    fun_prop
  exact hmultiplier.add
    ((hc.continuous.measurable.comp
      (measurable_canonicalNextPointAt hc k)).const_smul (coeff.penalty params))

/-- One fresh batch advances the complete numerical
pre-batch state. -/
noncomputable def transition
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ)
    (z : PreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    PreBatchState (n := n) (m := m) :=
  (canonicalNextPointAt h oracle coeff params Q B b k z, z.1.1,
    canonicalNextMultiplierAt h oracle coeff params Q B b k z,
    canonicalRawEstimateAt oracle Q B b k z.1.1 z.1.2.1
      z.1.2.2.2 z.2)

/-- The complete one-batch numerical transition is
measurable under the explicit global smoothness hypothesis on `c`. -/
lemma measurable_transition
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (transition h oracle coeff params Q B b k) := by
  unfold transition
  have hpoint : Measurable (fun z :
      PreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.1) := by
    fun_prop
  exact (measurable_canonicalNextPointAt hc k).prodMk
    (hpoint.prodMk ((measurable_canonicalNextMultiplierAt hc k).prodMk
      (measurable_canonicalRawEstimateAt oracle Q B b k)))

/-- The pre-batch state at time `k` is recursively
generated from exactly the batches with time index below `k`. -/
noncomputable def preBatchState
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (x₀ : EuclideanSpace ℝ (Fin n)) (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) :
    (k : ℕ) → (Fin k → ℕ → Ξ) → PreBatchState (n := n) (m := m)
  | 0, _ => (x₀, x₀, multiplier₀, 0)
  | k + 1, samples =>
      transition h oracle coeff params Q B b k
        (preBatchState h oracle x₀ multiplier₀ coeff params Q B b k
          (fun t i ↦ samples t.castSucc i), samples (Fin.last k))

/-- With no preceding batches, the state contains the initial point twice,
the initial multiplier, and a zero preceding raw estimate. -/
@[simp] theorem preBatchState_zero (history : Fin 0 → ℕ → Ξ) :
    preBatchState h oracle x₀ multiplier₀ coeff params Q B b 0 history =
      (x₀, x₀, multiplier₀, 0) := by
  simp only [preBatchState]

/-- The successor state advances the state from the prefix using the final
batch of the supplied history. -/
theorem preBatchState_succ (k : ℕ) (history : Fin (k + 1) → ℕ → Ξ) :
    preBatchState h oracle x₀ multiplier₀ coeff params Q B b (k + 1) history =
      transition h oracle coeff params Q B b k
        (preBatchState h oracle x₀ multiplier₀ coeff params Q B b k
          (fun t i ↦ history t.castSucc i), history (Fin.last k)) := by
  simp only [preBatchState]

/-- The canonical pre-batch state is measurable as a
function of its finite sample history. -/
lemma measurable_preBatchState
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (preBatchState h oracle x₀ multiplier₀ coeff params Q B b k) := by
  induction k with
  | zero =>
      simpa only [preBatchState] using
        (measurable_const : Measurable (fun _ : Fin 0 → ℕ → Ξ ↦
          ((x₀, x₀, multiplier₀, 0) :
            PreBatchState (n := n) (m := m))))
  | succ k ih =>
      let restrictHistory : (Fin (k + 1) → ℕ → Ξ) → Fin k → ℕ → Ξ :=
        fun samples t i ↦ samples t.castSucc i
      have hrestrictHistory : Measurable restrictHistory := by
        apply Measurable.of_eval
        intro t
        apply Measurable.of_eval
        intro i
        exact (measurable_pi_apply i).comp (measurable_pi_apply t.castSucc)
      have hstate : Measurable (fun samples ↦
          preBatchState h oracle x₀ multiplier₀ coeff params Q B b k
            (restrictHistory samples)) :=
        ih.comp hrestrictHistory
      have hbatch : Measurable (fun samples : Fin (k + 1) → ℕ → Ξ ↦
          samples (Fin.last k)) := measurable_pi_apply (Fin.last k)
      simpa only [preBatchState, restrictHistory,
        Function.comp_def] using
        (measurable_transition (h := h) (oracle := oracle)
          (coeff := coeff) (params := params) (Q := Q) (B := B) (b := b) hc k).comp
            (hstate.prodMk hbatch)

/-- The finite history at time `k` consists of the
canonical coordinate batches with time index below `k`. -/
@[expose] def sampleHistory (k : ℕ) (omega : CanonicalSampleSpace Ξ)
    (t : Fin k) (i : ℕ) : Ξ :=
  sample (Ξ := Ξ) t i omega

/-- Every finite canonical sample history is
measurable. -/
lemma measurable_sampleHistory (k : ℕ) :
    Measurable (sampleHistory (Ξ := Ξ) k) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply ((t : ℕ), i)

/-- The fresh batch at time `k` is the corresponding
row of the canonical coordinate array. -/
@[expose] def sampleBatch (k : ℕ) (omega : CanonicalSampleSpace Ξ) (i : ℕ) : Ξ :=
  sample (Ξ := Ξ) k i omega

/-- Every fresh canonical sample batch is measurable. -/
lemma measurable_sampleBatch (k : ℕ) :
    Measurable (sampleBatch (Ξ := Ξ) k) := by
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply (k, i)

/-- Evaluating the finite-history recursion on the
canonical coordinate array gives the numerical pre-batch state. -/
private noncomputable def state
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (x₀ : EuclideanSpace ℝ (Fin n)) (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ) :
    CanonicalSampleSpace Ξ → PreBatchState (n := n) (m := m) :=
  preBatchState h oracle x₀ multiplier₀ coeff params Q B b k ∘ sampleHistory k

/-- Every canonical pre-batch state is measurable
under the explicit global smoothness hypothesis on `c`. -/
private lemma measurable_state
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (state h oracle x₀ multiplier₀ coeff params Q B b k) := by
  unfold state
  exact (measurable_preBatchState (x₀ := x₀) (multiplier₀ := multiplier₀) hc k).comp
    (measurable_sampleHistory k)

/-- The canonical primal sequence is the current-point
projection of the pre-batch state. -/
private noncomputable def point
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (x₀ : EuclideanSpace ℝ (Fin n)) (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ)
    (omega : CanonicalSampleSpace Ξ) : EuclideanSpace ℝ (Fin n) :=
  (state h oracle x₀ multiplier₀ coeff params Q B b k omega).1

/-- The preceding-point projection stored in the
canonical pre-batch state. -/
private noncomputable def previousPoint
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (x₀ : EuclideanSpace ℝ (Fin n)) (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ)
    (omega : CanonicalSampleSpace Ξ) : EuclideanSpace ℝ (Fin n) :=
  (state h oracle x₀ multiplier₀ coeff params Q B b k omega).2.1

/-- The canonical multiplier sequence is the
multiplier projection of the pre-batch state. -/
private noncomputable def multiplier
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (x₀ : EuclideanSpace ℝ (Fin n)) (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ)
    (omega : CanonicalSampleSpace Ξ) : EuclideanSpace ℝ (Fin m) :=
  (state h oracle x₀ multiplier₀ coeff params Q B b k omega).2.2.1

/-- The preceding raw-estimate projection stored in
the canonical pre-batch state. -/
private noncomputable def previousRawEstimate
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (x₀ : EuclideanSpace ℝ (Fin n)) (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ)
    (omega : CanonicalSampleSpace Ξ) : EuclideanSpace ℝ (Fin n) :=
  (state h oracle x₀ multiplier₀ coeff params Q B b k omega).2.2.2

/-- The canonical primal step applies the model solver
to the pre-batch state and current sample batch. -/
private noncomputable def step
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (x₀ : EuclideanSpace ℝ (Fin n)) (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) (k : ℕ)
    (omega : CanonicalSampleSpace Ξ) : EuclideanSpace ℝ (Fin n) :=
  canonicalStepAt h oracle coeff params Q B b k
    (state h oracle x₀ multiplier₀ coeff params Q B b k omega, sampleBatch k omega)

/-- The canonical state at a successor time is the
one-batch transition from the preceding state. -/
private lemma state_succ (k : ℕ) (omega : CanonicalSampleSpace Ξ) :
    state h oracle x₀ multiplier₀ coeff params Q B b (k + 1) omega =
      transition h oracle coeff params Q B b k
        (state h oracle x₀ multiplier₀ coeff params Q B b k omega, sampleBatch k omega) := by
  have hhistory :
      (fun t : Fin k ↦ fun i ↦ sampleHistory (k + 1) omega t.castSucc i) =
        sampleHistory k omega := by
    funext t i
    rfl
  have hbatch : sampleHistory (k + 1) omega (Fin.last k) =
      sampleBatch k omega := by
    funext i
    simp only [sampleHistory, sampleBatch, sample, Fin.val_last]
  unfold state
  simp only [Function.comp_apply, preBatchState]
  rw [hhistory, hbatch]

/-- The explicit raw transition evaluated on the
canonical state equals the public recursive SPIDER raw estimate. -/
private lemma canonicalRawEstimate_eq_rawEstimate
    (k : ℕ) (omega : CanonicalSampleSpace Ξ) :
    canonicalRawEstimateAt oracle Q B b k
        (point h oracle x₀ multiplier₀ coeff params Q B b k omega)
        (previousPoint h oracle x₀ multiplier₀ coeff params Q B b k omega)
        (previousRawEstimate h oracle x₀ multiplier₀ coeff params Q B b k omega)
        (sampleBatch k omega) =
      SPIDER.rawEstimate oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
        (sample (Ξ := Ξ)) Q B b k omega := by
  induction k with
  | zero =>
      simp only [canonicalRawEstimateAt, Nat.zero_mod, ite_true,
        SPIDER.rawEstimate, point, state, sampleBatch, sample,
        preBatchState, Function.comp_apply]
  | succ k ih =>
      by_cases hrefresh : (k + 1) % Q = 0
      · rw [canonicalRawEstimateAt, ite_eq_left hrefresh,
          SPIDER.rawEstimate_of_refresh oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
            (sample (Ξ := Ξ)) Q B b (k + 1) omega hrefresh]
        rfl
      · rw [canonicalRawEstimateAt, ite_eq_right hrefresh,
          SPIDER.rawEstimate_of_update oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
            (sample (Ξ := Ξ)) Q B b k omega hrefresh]
        have ihState :
            canonicalRawEstimateAt oracle Q B b k
                (state h oracle x₀ multiplier₀ coeff params Q B b k omega).1
                (state h oracle x₀ multiplier₀ coeff params Q B b k omega).2.1
                (state h oracle x₀ multiplier₀ coeff params Q B b k omega).2.2.2
                (sampleBatch k omega) =
              SPIDER.rawEstimate oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
                (sample (Ξ := Ξ)) Q B b k omega := by
          simpa only [point, previousPoint, previousRawEstimate] using ih
        unfold previousRawEstimate previousPoint
        rw [state_succ]
        simp only [transition, point]
        rw [ihState]
        rfl

/-- The preceding-point state projection is the
previous member of the canonical primal sequence. -/
private lemma previousPoint_eq_point_pred
    (k : ℕ) (omega : CanonicalSampleSpace Ξ) :
    previousPoint h oracle x₀ multiplier₀ coeff params Q B b k omega =
      point h oracle x₀ multiplier₀ coeff params Q B b (k - 1) omega := by
  cases k with
  | zero =>
      rw [Nat.zero_sub]
      rfl
  | succ k =>
      rw [previousPoint, state_succ]
      simp only [transition, point, Nat.add_sub_cancel]

/-- The preceding raw-estimate state projection is
zero initially and otherwise equals the previous public SPIDER estimate. -/
private lemma previousRawEstimate_eq
    (k : ℕ) (omega : CanonicalSampleSpace Ξ) :
    previousRawEstimate h oracle x₀ multiplier₀ coeff params Q B b k omega =
      if k = 0 then 0 else
        SPIDER.rawEstimate oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
          (sample (Ξ := Ξ)) Q B b (k - 1) omega := by
  cases k with
  | zero =>
      simp only [previousRawEstimate, state,
        preBatchState, Function.comp_apply, ite_true]
  | succ k =>
      rw [previousRawEstimate, state_succ]
      simp only [transition, Nat.succ_ne_zero, ite_false,
        Nat.add_sub_cancel]
      exact canonicalRawEstimate_eq_rawEstimate (x₀ := x₀) (multiplier₀ := multiplier₀) k omega

/-- The canonical pre-batch state is exactly the tuple
used in the trajectory freshness law. -/
private lemma state_eq_preBatchTuple
    (k : ℕ) (omega : CanonicalSampleSpace Ξ) :
    state h oracle x₀ multiplier₀ coeff params Q B b k omega =
      (point h oracle x₀ multiplier₀ coeff params Q B b k omega,
        point h oracle x₀ multiplier₀ coeff params Q B b (k - 1) omega,
        multiplier h oracle x₀ multiplier₀ coeff params Q B b k omega,
        if k = 0 then 0 else
          SPIDER.rawEstimate oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
            (sample (Ξ := Ξ)) Q B b (k - 1) omega) := by
  rw [← previousPoint_eq_point_pred (x₀ := x₀) (multiplier₀ := multiplier₀) k omega,
    ← previousRawEstimate_eq (x₀ := x₀) (multiplier₀ := multiplier₀) k omega]
  rfl

/-- The canonical primal sequence starts at `x₀`. -/
private lemma point_zero (omega : CanonicalSampleSpace Ξ) :
    point h oracle x₀ multiplier₀ coeff params Q B b 0 omega = x₀ := by
  rfl

/-- The canonical multiplier sequence starts at
`multiplier₀`. -/
private lemma multiplier_zero (omega : CanonicalSampleSpace Ξ) :
    multiplier h oracle x₀ multiplier₀ coeff params Q B b 0 omega = multiplier₀ := by
  rfl

/-- Every canonical primal step minimizes the model
driven by the projected public SPIDER estimate. -/
private lemma minimizes_step (k : ℕ) (omega : CanonicalSampleSpace Ξ) :
    IsMinOn (stepModelWithGradient c
      (SPIDER.estimate h.gradientBound oracle
        (point h oracle x₀ multiplier₀ coeff params Q B b) (sample (Ξ := Ξ)) Q B b k omega)
      (coeff.penalty params)
      (coeff.proximal params)
      (point h oracle x₀ multiplier₀ coeff params Q B b k omega)
      (multiplier h oracle x₀ multiplier₀ coeff params Q B b k omega)) Set.univ
      (step h oracle x₀ multiplier₀ coeff params Q B b k omega) := by
  have hraw := canonicalRawEstimate_eq_rawEstimate (h := h) (oracle := oracle)
    (x₀ := x₀) (multiplier₀ := multiplier₀) (coeff := coeff) (params := params)
    (Q := Q) (B := B) (b := b) k omega
  have hrawState :
      canonicalRawEstimateAt oracle Q B b k
          (state h oracle x₀ multiplier₀ coeff params Q B b k omega).1
          (state h oracle x₀ multiplier₀ coeff params Q B b k omega).2.1
          (state h oracle x₀ multiplier₀ coeff params Q B b k omega).2.2.2
          (sampleBatch k omega) =
        SPIDER.rawEstimate oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
          (sample (Ξ := Ξ)) Q B b k omega := by
    simpa only [point, previousPoint, previousRawEstimate] using hraw
  unfold step canonicalStepAt canonicalModelInputAt canonicalClippedEstimateAt
  simp only [Function.comp_apply, point, multiplier,
    SPIDER.estimate_apply]
  rw [hrawState]
  exact Run.modelStep_minimizes c (coeff.penalty params) (coeff.proximal params)
    _ _ _ (coeff.rho_pos params) (coeff.beta_pos params)

/-- The canonical primal sequence advances by its
stored step. -/
private lemma point_succ (k : ℕ) (omega : CanonicalSampleSpace Ξ) :
    point h oracle x₀ multiplier₀ coeff params Q B b (k + 1) omega =
      point h oracle x₀ multiplier₀ coeff params Q B b k omega +
        step h oracle x₀ multiplier₀ coeff params Q B b k omega := by
  rw [point, state_succ]
  rfl

/-- The canonical multiplier sequence performs the
classical LALM dual update. -/
private lemma multiplier_succ (k : ℕ) (omega : CanonicalSampleSpace Ξ) :
    multiplier h oracle x₀ multiplier₀ coeff params Q B b (k + 1) omega =
      multiplier h oracle x₀ multiplier₀ coeff params Q B b k omega +
        coeff.penalty params •
          c (point h oracle x₀ multiplier₀ coeff params Q B b (k + 1) omega) := by
  rw [multiplier, state_succ]
  simp only [transition, canonicalNextMultiplierAt]
  rw [point_succ]
  rfl

/-- Every canonical primal point is measurable under
the explicit global smoothness hypothesis on `c`. -/
private lemma measurable_point
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (point h oracle x₀ multiplier₀ coeff params Q B b k) := by
  unfold point
  exact measurable_fst.comp (measurable_state (x₀ := x₀) (multiplier₀ := multiplier₀) hc k)

/-- Every canonical multiplier is measurable under
the explicit global smoothness hypothesis on `c`. -/
private lemma measurable_multiplier
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (multiplier h oracle x₀ multiplier₀ coeff params Q B b k) := by
  unfold multiplier
  exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
    (measurable_state (x₀ := x₀) (multiplier₀ := multiplier₀) hc k)

/-- Every canonical primal step is measurable under
the explicit global smoothness hypothesis on `c`. -/
private lemma measurable_step
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (step h oracle x₀ multiplier₀ coeff params Q B b k) := by
  unfold step
  exact (measurable_canonicalStepAt hc k).comp
    ((measurable_state (x₀ := x₀) (multiplier₀ := multiplier₀) hc k).prodMk (measurable_sampleBatch k))

/-- Every public raw SPIDER estimate generated by the
canonical recursion is measurable. -/
private lemma measurable_rawEstimate
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    Measurable (SPIDER.rawEstimate oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
      (sample (Ξ := Ξ)) Q B b k) := by
  induction k with
  | zero =>
      simp only [SPIDER.rawEstimate]
      exact (Finset.measurable_sum (Finset.range B) fun i _ ↦
        oracle.measurable_sampleGradient.comp
          ((measurable_point (h := h) (oracle := oracle) (x₀ := x₀)
            (multiplier₀ := multiplier₀) (coeff := coeff) (params := params)
            (Q := Q) (B := B) (b := b) hc 0).prodMk
              (measurable_sample (Ξ := Ξ) 0 i))).const_smul ((B : ℝ)⁻¹)
  | succ k ih =>
      by_cases hrefresh : (k + 1) % Q = 0
      · simp only [SPIDER.rawEstimate, ite_eq_left hrefresh]
        exact (Finset.measurable_sum (Finset.range B) fun i _ ↦
          oracle.measurable_sampleGradient.comp
            ((measurable_point (h := h) (oracle := oracle) (x₀ := x₀)
              (multiplier₀ := multiplier₀) (coeff := coeff) (params := params)
              (Q := Q) (B := B) (b := b) hc (k + 1)).prodMk
                (measurable_sample (Ξ := Ξ) (k + 1) i))).const_smul ((B : ℝ)⁻¹)
      · simp only [SPIDER.rawEstimate, ite_eq_right hrefresh]
        exact ih.add
          ((Finset.measurable_sum (Finset.range b) fun i _ ↦
            (oracle.measurable_sampleGradient.comp
                ((measurable_point (h := h) (oracle := oracle) (x₀ := x₀)
              (multiplier₀ := multiplier₀) (coeff := coeff) (params := params)
                  (Q := Q) (B := B) (b := b) hc (k + 1)).prodMk
                    (measurable_sample (Ξ := Ξ) (k + 1) i))).sub
              (oracle.measurable_sampleGradient.comp
                ((measurable_point (h := h) (oracle := oracle) (x₀ := x₀)
              (multiplier₀ := multiplier₀) (coeff := coeff) (params := params)
                  (Q := Q) (B := B) (b := b) hc k).prodMk
                    (measurable_sample (Ξ := Ξ) (k + 1) i)))).const_smul
              ((b : ℝ)⁻¹))

/-- The sigma-algebra of one canonical coordinate is
the oracle sigma-algebra pulled back by its coordinate projection. -/
abbrev sampleCoordinateSigma (ki : ℕ × ℕ) :
    MeasurableSpace (CanonicalSampleSpace Ξ) :=
  MeasurableSpace.comap (sample (Ξ := Ξ) ki.1 ki.2) inferInstance

/-- Every coordinate sigma-algebra lies below the
ambient product sigma-algebra. -/
lemma sampleCoordinateSigma_le (ki : ℕ × ℕ) :
    sampleCoordinateSigma (Ξ := Ξ) ki ≤
      (inferInstance : MeasurableSpace (CanonicalSampleSpace Ξ)) := by
  unfold sampleCoordinateSigma
  exact (measurable_sample (Ξ := Ξ) ki.1 ki.2).comap_le

/-- The coordinate sigma-algebras of the canonical
product space are mutually independent. -/
lemma iIndep_sampleCoordinateSigma :
    ProbabilityTheory.iIndep
      (fun ki : ℕ × ℕ ↦ sampleCoordinateSigma (Ξ := Ξ) ki)
      (canonicalProductMeasure ν) := by
  simpa only [sampleCoordinateSigma] using
    (sample_iIndepFun (Ξ := Ξ) (ν := ν)).iIndep

/-- The past coordinate set consists of all sample
indices whose time component is strictly below `k`. -/
@[expose] def pastSampleIndexSet (k : ℕ) : Set (ℕ × ℕ) :=
  {ki | ki.1 < k}

/-- The current coordinate set consists of the entire
sample row at time `k`. -/
@[expose] def currentSampleIndexSet (k : ℕ) : Set (ℕ × ℕ) :=
  {ki | ki.1 = k}

/-- Past and current sample-coordinate sets are
disjoint. -/
lemma past_current_disjoint (k : ℕ) :
    Disjoint (pastSampleIndexSet k) (currentSampleIndexSet k) := by
  rw [Set.disjoint_left]
  rintro ⟨t, i⟩ htPast htCurrent
  simp only [pastSampleIndexSet, Set.mem_ofPred_eq] at htPast
  simp only [currentSampleIndexSet, Set.mem_ofPred_eq] at htCurrent
  omega

/-- The past sigma-algebra is generated by all
coordinate samples whose time index is below `k`. -/
abbrev pastSampleSigma (k : ℕ) :
    MeasurableSpace (CanonicalSampleSpace Ξ) :=
  ⨆ ki ∈ pastSampleIndexSet k, sampleCoordinateSigma (Ξ := Ξ) ki

/-- The current-batch sigma-algebra is generated by
all coordinate samples in the row at time `k`. -/
abbrev currentSampleSigma (k : ℕ) :
    MeasurableSpace (CanonicalSampleSpace Ξ) :=
  ⨆ ki ∈ currentSampleIndexSet k, sampleCoordinateSigma (Ξ := Ξ) ki

/-- The finite sample history is measurable with
respect to the sigma-algebra generated by past coordinates. -/
lemma measurable_sampleHistory_past (k : ℕ) :
    Measurable[pastSampleSigma (Ξ := Ξ) k]
      (sampleHistory (Ξ := Ξ) k) := by
  apply Measurable.of_comap_le
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro i
  have hmem : ((t : ℕ), i) ∈ pastSampleIndexSet k := by
    simp only [pastSampleIndexSet, Set.mem_ofPred_eq]
    exact t.isLt
  unfold sampleHistory pastSampleSigma sampleCoordinateSigma sample
  exact le_iSup_of_le ((t : ℕ), i) (le_iSup_of_le hmem le_rfl)

/-- The fresh sample batch is measurable with respect
to the sigma-algebra generated by its current coordinate row. -/
lemma measurable_sampleBatch_current (k : ℕ) :
    Measurable[currentSampleSigma (Ξ := Ξ) k]
      (sampleBatch (Ξ := Ξ) k) := by
  apply Measurable.of_comap_le
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro i
  have hmem : (k, i) ∈ currentSampleIndexSet k := by
    simp only [currentSampleIndexSet, Set.mem_ofPred_eq]
  unfold sampleBatch currentSampleSigma sampleCoordinateSigma sample
  exact le_iSup_of_le (k, i) (le_iSup_of_le hmem le_rfl)

/-- The canonical finite past history is independent
of the current fresh sample batch. -/
lemma indepFun_sampleHistory_sampleBatch (k : ℕ) :
    ProbabilityTheory.IndepFun (sampleHistory (Ξ := Ξ) k)
      (sampleBatch (Ξ := Ξ) k) (canonicalProductMeasure ν) := by
  have hgrouped : ProbabilityTheory.Indep
      (pastSampleSigma (Ξ := Ξ) k) (currentSampleSigma (Ξ := Ξ) k)
      (canonicalProductMeasure ν) := by
    unfold pastSampleSigma currentSampleSigma
    exact ProbabilityTheory.indep_iSup_of_disjoint
      (sampleCoordinateSigma_le (Ξ := Ξ))
      (iIndep_sampleCoordinateSigma (Ξ := Ξ) (ν := ν))
      (past_current_disjoint k)
  unfold ProbabilityTheory.IndepFun
  exact ProbabilityTheory.indep_of_indep_of_le hgrouped
    (measurable_sampleHistory_past (Ξ := Ξ) k).comap_le
    (measurable_sampleBatch_current (Ξ := Ξ) k).comap_le

/-- The canonical state determined by past batches is
independent of the fresh batch at time `k`. -/
private lemma indepFun_state_sampleBatch
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    ProbabilityTheory.IndepFun (state h oracle x₀ multiplier₀ coeff params Q B b k)
      (sampleBatch (Ξ := Ξ) k) (canonicalProductMeasure ν) := by
  have hindependent : ProbabilityTheory.IndepFun
      (preBatchState h oracle x₀ multiplier₀ coeff params Q B b k ∘ sampleHistory k)
      (id ∘ sampleBatch k) (canonicalProductMeasure ν) :=
    (indepFun_sampleHistory_sampleBatch (Ξ := Ξ) (ν := ν) k).comp
      (measurable_preBatchState (x₀ := x₀) (multiplier₀ := multiplier₀) hc k) measurable_id
  simpa only [state, Function.comp_def, id_eq] using hindependent

/-- The exact pre-batch tuple required by a stochastic
run is independent of the fresh coordinate batch. -/
private lemma independent_preBatchState_sample
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    ProbabilityTheory.IndepFun
      (fun omega : CanonicalSampleSpace Ξ ↦
        (point h oracle x₀ multiplier₀ coeff params Q B b k omega,
          point h oracle x₀ multiplier₀ coeff params Q B b (k - 1) omega,
          multiplier h oracle x₀ multiplier₀ coeff params Q B b k omega,
          if k = 0 then 0 else
            SPIDER.rawEstimate oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
              (sample (Ξ := Ξ)) Q B b (k - 1) omega))
      (fun omega i ↦ sample (Ξ := Ξ) k i omega)
      (canonicalProductMeasure ν) := by
  have hstate :
      (fun omega : CanonicalSampleSpace Ξ ↦
        (point h oracle x₀ multiplier₀ coeff params Q B b k omega,
          point h oracle x₀ multiplier₀ coeff params Q B b (k - 1) omega,
          multiplier h oracle x₀ multiplier₀ coeff params Q B b k omega,
          if k = 0 then 0 else
            SPIDER.rawEstimate oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
              (sample (Ξ := Ξ)) Q B b (k - 1) omega)) =
        state h oracle x₀ multiplier₀ coeff params Q B b k := by
    funext omega
    exact (state_eq_preBatchTuple (x₀ := x₀) (multiplier₀ := multiplier₀) k omega).symm
  rw [hstate]
  exact indepFun_state_sampleBatch (x₀ := x₀) (multiplier₀ := multiplier₀) hc k

/-- Canonical raw estimates are almost everywhere
measurable under the product law. -/
private lemma aemeasurable_rawEstimate
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    AEMeasurable (SPIDER.rawEstimate oracle (point h oracle x₀ multiplier₀ coeff params Q B b)
      (sample (Ξ := Ξ)) Q B b k) (canonicalProductMeasure ν) :=
  (measurable_rawEstimate (x₀ := x₀) (multiplier₀ := multiplier₀) hc k).aemeasurable

/-- Canonical primal points are almost everywhere
measurable under the product law. -/
private lemma aemeasurable_point
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    AEMeasurable (point h oracle x₀ multiplier₀ coeff params Q B b k)
      (canonicalProductMeasure ν) :=
  (measurable_point (x₀ := x₀) (multiplier₀ := multiplier₀) hc k).aemeasurable

/-- Canonical multipliers are almost everywhere
measurable under the product law. -/
private lemma aemeasurable_multiplier
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    AEMeasurable (multiplier h oracle x₀ multiplier₀ coeff params Q B b k)
      (canonicalProductMeasure ν) :=
  (measurable_multiplier (x₀ := x₀) (multiplier₀ := multiplier₀) hc k).aemeasurable

/-- Canonical model steps are almost everywhere
measurable under the product law. -/
private lemma aemeasurable_step
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k : ℕ) :
    AEMeasurable (step h oracle x₀ multiplier₀ coeff params Q B b k)
      (canonicalProductMeasure ν) :=
  (measurable_step (x₀ := x₀) (multiplier₀ := multiplier₀) hc k).aemeasurable

/-- The explicit canonical finite-history stochastic
run on the product sample space. -/
noncomputable def trajectory
    (coeff : PositivePenaltyParameters Param)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) :
    StochasticRun.Trajectory (coeff := coeff) h oracle (canonicalProductMeasure ν)
      x₀ multiplier₀ params Q B b :=
  show StochasticRun.TrajectoryData (coeff := coeff) h oracle
    (canonicalProductMeasure ν) x₀ multiplier₀ params Q B b from
  { sample := sample
    point := point h oracle x₀ multiplier₀ coeff params Q B b
    multiplier := multiplier h oracle x₀ multiplier₀ coeff params Q B b
    step := step h oracle x₀ multiplier₀ coeff params Q B b
    hasLaw_sample := sample_hasLaw
    independent_sample := sample_iIndepFun
    independent_preBatchState_sample :=
      independent_preBatchState_sample hc
    aemeasurable_rawEstimate := aemeasurable_rawEstimate hc
    aemeasurable_point := aemeasurable_point hc
    aemeasurable_multiplier := aemeasurable_multiplier hc
    aemeasurable_step := aemeasurable_step hc
    point_zero := point_zero
    multiplier_zero := multiplier_zero
    minimizes_step := minimizes_step
    point_succ := point_succ
    multiplier_succ := multiplier_succ }

/-- The canonical run reads the corresponding product
coordinate at every iteration and batch position. -/
@[simp] theorem trajectory_sample
    (coeff : PositivePenaltyParameters Param)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) :
    (trajectory (h := h) (oracle := oracle) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) coeff
      (Q := Q) (B := B) (b := b) hc).sample = sample := by
  rfl

/-- The canonical product space supports a stochastic
run for arbitrary positive refresh and batch sizes. -/
theorem trajectory_nonempty
    (coeff : PositivePenaltyParameters Param)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) :
    Nonempty (StochasticRun.Trajectory (coeff := coeff) h oracle (canonicalProductMeasure ν)
      x₀ multiplier₀ params Q B b) := by
  exact ⟨trajectory coeff hc⟩

/-- The canonical product-space trajectory at the SPIDER schedule for horizon
`K`, using the supplied error-step weight to set the inner batch size. -/
@[expose] noncomputable def scheduledTrajectory
    (coeff : PositivePenaltyParameters Param) (errorStepWeight : ℝ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (K : ℕ) :
    StochasticRun.ScheduledTrajectory h oracle (canonicalProductMeasure ν)
      x₀ multiplier₀ coeff params errorStepWeight K :=
  trajectory coeff (Q := SPIDER.refreshPeriod K) (B := SPIDER.refreshBatchSize K)
    (b := SPIDER.roundedInnerBatchSize errorStepWeight oracle.meanSquareLipschitz
      (SPIDER.refreshPeriod K)) hc

/-- The scheduled trajectory reads the coordinate indexed by each iteration
and batch position. -/
@[simp] theorem scheduledTrajectory_sample
    (coeff : PositivePenaltyParameters Param) (errorStepWeight : ℝ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (K : ℕ) :
    (scheduledTrajectory (h := h) (oracle := oracle) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params) coeff errorStepWeight hc K).sample =
        sample := by
  rfl

/-- For each natural horizon, the scheduled trajectory on the canonical
product space is inhabited when the constraint map is globally smooth. -/
theorem scheduledTrajectory_nonempty
    (coeff : PositivePenaltyParameters Param) (errorStepWeight : ℝ)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (K : ℕ) :
    Nonempty (StochasticRun.ScheduledTrajectory h oracle (canonicalProductMeasure ν)
      x₀ multiplier₀ coeff params errorStepWeight K) :=
  ⟨scheduledTrajectory coeff errorStepWeight hc K⟩

end CanonicalRun

/-- A canonical realization consists of the product probability
law on `(ℕ × ℕ) → Ξ` together with the measurable finite-history LALM run
driven by its iid coordinate samples. -/
structure CanonicalRealization
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (coeff : PositivePenaltyParameters Param) (params : Param) (Q B b : ℕ+) where
  /-- The LALM stochastic run on the canonical infinite-product sample space. -/
  run : StochasticRun.Trajectory (coeff := coeff) h oracle (canonicalProductMeasure ν)
    x₀ multiplier₀ params Q B b

/-- The canonical finite-history construction yields
a realization for arbitrary positive refresh and batch sizes. -/
@[expose] noncomputable def canonicalRealization
    (coeff : PositivePenaltyParameters Param)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) :
    CanonicalRealization h oracle x₀ multiplier₀ coeff params Q B b :=
  CanonicalRealization.mk (CanonicalRun.trajectory coeff hc)

/-- The type of canonical realizations is nonempty
under the explicit global smoothness condition used by the solver. -/
theorem canonicalRealization_nonempty
    (coeff : PositivePenaltyParameters Param)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) :
    Nonempty (CanonicalRealization h oracle x₀ multiplier₀ coeff params Q B b) := by
  exact ⟨canonicalRealization coeff hc⟩

end LALM

end
