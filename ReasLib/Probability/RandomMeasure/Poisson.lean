/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomMeasure
public import ReasLib.Probability.RandomMeasure.IndependentIncrements
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Poisson.Basic

import ReasLib.Probability.Distributions.Poisson.Moments
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Poisson point processes

A Poisson point process is a random measure with independent increments whose counts on
bounded measurable sets of finite intensity have Poisson laws. This module defines the
law of the process and computes the joint Laplace transform of counts on finitely many
disjoint cells by factoring the expectation into one-cell terms.

The module also defines the void probabilities and formulates the void characterization
for count-valued random measures with an intensity that vanishes on singletons.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E] [TopologicalSpace E] [Bornology E]

/-- A Poisson point process of intensity `μ` under `P` is a random measure with independent
increments and locally finite intensity `μ`. For each bounded measurable set `A` of finite
`μ`-mass, its evaluation has Poisson law with parameter `(μ A).toNNReal`, mapped into
`ℝ≥0∞` by the natural-number embedding. -/
@[expose]
def IsPoissonPointProcess
    (μ : Measure E) (P : ProbabilityMeasure Ω) (X : Ω → Measure E) : Prop :=
  IsRandomMeasure P X ∧
  HasIndependentIncrements P X ∧
  IsLocallyFiniteMeasure μ ∧
  ∀ ⦃A : Set E⦄, MeasurableSet A → Bornology.IsBounded A → (μ A) ≠ ⊤ →
    HasLaw (fun ω ↦ X ω A)
      (Measure.map (fun n : ℕ ↦ (n : ENNReal)) (poissonMeasure (μ A).toNNReal))
      (P : Measure Ω)

/-- A map is a Poisson point process of intensity `μ` under `P` exactly when it is a random
measure with independent increments, `μ` is locally finite, and each bounded measurable-set
evaluation of finite `μ`-mass has the corresponding Poisson law on `ℝ≥0∞`. -/
theorem isPoissonPointProcess_iff
    (μ : Measure E) (P : ProbabilityMeasure Ω) (X : Ω → Measure E) :
    IsPoissonPointProcess μ P X ↔
      IsRandomMeasure P X ∧
      HasIndependentIncrements P X ∧
      IsLocallyFiniteMeasure μ ∧
      ∀ ⦃A : Set E⦄, MeasurableSet A → Bornology.IsBounded A → (μ A) ≠ ⊤ →
        HasLaw (fun ω ↦ X ω A)
          (Measure.map (fun n : ℕ ↦ (n : ENNReal)) (poissonMeasure (μ A).toNNReal))
          (P : Measure Ω) := by
  -- The theorem is the direct unfolding of the defining conjunction.
  rfl

/-- The law `PPP_μ` attached to a Poisson point process is the pushforward of the ambient
probability law along the supplied random measure. -/
@[expose]
noncomputable def poissonPointProcessLaw
    (μ : Measure E) (P : ProbabilityMeasure Ω) (X : Ω → Measure E)
    (hX : IsPoissonPointProcess μ P X) : ProbabilityMeasure (Measure E) :=
  P.map X

/-- The companion law `PPP_μ` is the pushforward probability measure of `P` by the Poisson point
process `X`. -/
theorem poissonPointProcessLaw_def
    (μ : Measure E) (P : ProbabilityMeasure Ω) (X : Ω → Measure E)
    (hX : IsPoissonPointProcess μ P X) :
    poissonPointProcessLaw μ P X hX = P.map X := by
  -- The companion law is defined as this pushforward probability measure.
  rfl

section

open scoped ENNReal

/-- The real conversion of a Poisson point-process count on a bounded measurable set
`A` of finite intensity has the Poisson law of rate `(μ A).toNNReal` cast to the reals. -/
theorem IsPoissonPointProcess.hasLaw_toReal_eval
    {μ : Measure E} {P : ProbabilityMeasure Ω} {X : Ω → Measure E}
    (hX : IsPoissonPointProcess μ P X)
    {A : Set E} (hA : MeasurableSet A) (hA_bdd : Bornology.IsBounded A)
    (hA_finite : μ A ≠ ⊤) :
    HasLaw (fun ω ↦ (X ω A).toReal)
      (Measure.map (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (μ A).toNNReal))
      (P : Measure Ω) := by
  have hCountLaw :
      HasLaw (fun ω ↦ X ω A)
        (Measure.map (fun n : ℕ ↦ (n : ℝ≥0∞)) (poissonMeasure (μ A).toNNReal))
        (P : Measure Ω) :=
    hX.2.2.2 hA hA_bdd hA_finite
  have hToRealLaw :
      HasLaw ENNReal.toReal
        (Measure.map (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (μ A).toNNReal))
        (Measure.map (fun n : ℕ ↦ (n : ℝ≥0∞)) (poissonMeasure (μ A).toNNReal)) := by
    refine ⟨ENNReal.measurable_toReal.aemeasurable, ?_⟩
    -- Proof comment: on natural numbers, `ENNReal.toReal` recovers the ordinary cast to `ℝ`.
    rw [AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_toReal.aemeasurable
      (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).aemeasurable]
    simp [Function.comp_def]
  -- Compose the count law with `ENNReal.toReal` to obtain the law on the reals.
  exact hToRealLaw.comp hCountLaw

/-- On a bounded measurable cell of finite intensity, a Poisson point-process count
converted to the reals has exponential moment `exp (intensity * (exp u - 1))`. -/
private theorem poissonCountToReal_expMul_expectation_onBoundedSet
    (P : ProbabilityMeasure Ω) (ν : Measure E) (X : Ω → Measure E)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X)
    {A : Set E} (hA : MeasurableSet A) (hA_bdd : Bornology.IsBounded A)
    (hA_finite : ν A ≠ ⊤) (u : ℝ) :
    ∫ ω, Real.exp (u * (X ω A).toReal) ∂(P : Measure Ω) =
      Real.exp ((ν A).toReal * (Real.exp u - 1)) := by
  have hLaw := hX.hasLaw_toReal_eval hA hA_bdd hA_finite
  have hExpMeas :
      AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (u * x))
        (Measure.map (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (ν A).toNNReal)) := by
    -- The scalar exponential kernel is continuous, hence strongly measurable.
    exact
      ((measurable_const.mul measurable_id).exp.aestronglyMeasurable :
        AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (u * x))
          (Measure.map (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (ν A).toNNReal)))
  have hMap :
      mgf id (Measure.map (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (ν A).toNNReal)) u =
        mgf (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (ν A).toNNReal) u := by
    simpa using
      congrFun
        (ProbabilityTheory.mgf_id_map
          (μ := poissonMeasure (ν A).toNNReal)
          ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aemeasurable))
        u
  -- Evaluate the expectation under the transported count law, then collapse the
  -- Poisson mgf explicitly.
  calc
    ∫ ω, Real.exp (u * (X ω A).toReal) ∂(P : Measure Ω)
      = ∫ x, Real.exp (u * x) ∂(Measure.map (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (ν A).toNNReal)) := by
          exact hLaw.integral_comp hExpMeas
    _ = mgf id (Measure.map (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (ν A).toNNReal)) u := by
          rfl
    _ = mgf (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (ν A).toNNReal) u := hMap
    _ = Real.exp ((((ν A).toNNReal : NNReal) : ℝ) * (Real.exp u - 1)) := by
          exact mgf_cast_poissonMeasure (ν A).toNNReal u
    _ = Real.exp ((ν A).toReal * (Real.exp u - 1)) := by
          simp [ENNReal.coe_toNNReal_eq_toReal]

/-- The joint Laplace transform of the real-converted counts on pairwise disjoint bounded
measurable cells of finite intensity factors into the one-cell Poisson terms. -/
theorem disjointBoundedStepLaplaceTransform
    (P : ProbabilityMeasure Ω) (ν : Measure E) (X : Ω → Measure E)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X)
    {ι : Type*} [Fintype ι] (A : ι → Set E) (a : ι → NNReal)
    (hA : ∀ i, MeasurableSet (A i)) (hA_bdd : ∀ i, Bornology.IsBounded (A i))
    (hA_finite : ∀ i, ν (A i) ≠ ⊤)
    (hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    ∫ ω, Real.exp (-∑ i, (a i : ℝ) * (X ω (A i)).toReal) ∂(P : Measure Ω) =
      Real.exp (∑ i, (ν (A i)).toReal * (Real.exp (-(a i : ℝ)) - 1)) := by
  have hCountIndep :
      iIndepFun (fun i ω ↦ X ω (A i)) (P : Measure Ω) := by
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    apply iIndepFun.of_precomp e.surjective
    exact hX.2.1 _ (fun i ↦ A (e i)) (fun i ↦ hA (e i))
      (fun _ _ hij ↦ hdisj (fun h ↦ hij (e.injective h)))
  have hToRealIndep :
      iIndepFun (fun i ω ↦ (X ω (A i)).toReal) (P : Measure Ω) := by
    -- Move the independent bounded-cell count family through `ENNReal.toReal`
    -- once so the scalar exponential-moment route applies coordinatewise.
    exact hCountIndep.comp (fun _ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)
  let Y : ι → Ω → ℝ := fun i ω ↦ Real.exp ((-(a i : ℝ)) * (X ω (A i)).toReal)
  have hYIndep : iIndepFun Y (P : Measure Ω) := by
    -- Independence is preserved under the coordinatewise exponential kernels.
    refine hToRealIndep.comp (fun i x ↦ Real.exp ((-(a i : ℝ)) * x)) ?_
    intro i
    exact (measurable_const.mul measurable_id).exp
  have hY_meas : ∀ i, Measurable (Y i) := by
    intro i
    -- Random-measure evaluation is measurable on measurable cells, and the
    -- exponential kernel is continuous.
    have hCellMeas : Measurable (fun ω ↦ (X ω (A i)).toReal) :=
      ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hA i)).comp hX.1.measurable)
    exact (measurable_const.mul hCellMeas).exp
  have hY_aestronglyMeasurable :
      ∀ i, AEStronglyMeasurable (Y i) (P : Measure Ω) := fun i ↦
        (hY_meas i).aestronglyMeasurable
  -- Factor the finite exponential of the sum into a product of one-cell
  -- terms, and apply independent increments only once at that product layer.
  calc
    ∫ ω, Real.exp (-∑ i, (a i : ℝ) * (X ω (A i)).toReal) ∂(P : Measure Ω)
      = ∫ ω, ∏ i, Y i ω ∂(P : Measure Ω) := by
          apply integral_congr_ae
          filter_upwards [] with ω
          calc
            Real.exp (-∑ i, (a i : ℝ) * (X ω (A i)).toReal)
                = Real.exp (∑ i, (-(a i : ℝ) * (X ω (A i)).toReal)) := by
                    congr 1
                    simp
            _ = ∏ i, Y i ω := by
                  rw [Real.exp_sum]
    _ = ∏ i, ∫ ω, Y i ω ∂(P : Measure Ω) := by
          exact hYIndep.integral_fun_prod_eq_prod_integral hY_aestronglyMeasurable
    _ = ∏ i, Real.exp ((ν (A i)).toReal * (Real.exp (-(a i : ℝ)) - 1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simpa [Y, mul_comm, mul_left_comm, mul_assoc] using
            poissonCountToReal_expMul_expectation_onBoundedSet
              P ν X hX (hA i) (hA_bdd i) (hA_finite i) (-(a i : ℝ))
    _ = Real.exp (∑ i, (ν (A i)).toReal * (Real.exp (-(a i : ℝ)) - 1)) := by
          rw [← Real.exp_sum]

/-- The joint Laplace transform of the real-converted counts of a Poisson point process on
pairwise disjoint bounded measurable cells of `ℝ≥0` is the exponential of the sum of their
intensity masses times `exp (-a i) - 1`, for nonnegative weights `a i`. -/
theorem disjointBoundedStepLaplaceTransformNNReal
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal) (X : Ω → Measure NNReal)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X)
    {ι : Type*} [Fintype ι] (A : ι → Set NNReal) (a : ι → NNReal)
    (hA : ∀ i, MeasurableSet (A i)) (hA_bdd : ∀ i, Bornology.IsBounded (A i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    ∫ ω, Real.exp (-∑ i, (a i : ℝ) * (X ω (A i)).toReal) ∂(P : Measure Ω) =
      Real.exp (∑ i, (ν (A i)).toReal * (Real.exp (-(a i : ℝ)) - 1)) := by
  have hcompacts : IsFiniteMeasureOnCompacts ν :=
    @isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure NNReal _ _ ν hX.2.2.1
  exact disjointBoundedStepLaplaceTransform P ν X hX A a hA hA_bdd
    (fun i ↦ (@Bornology.IsBounded.measure_lt_top NNReal _ _ _ ν hcompacts (A i) (hA_bdd i)).ne)
    hdisj

end

end ProbabilityTheory

namespace ProbabilityTheory

open scoped ENNReal

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [PseudoMetricSpace E] [MeasurableSpace E]

/-- A random measure has Poisson void probabilities with intensity `μ` under `P` when
the probability of zero mass on each bounded measurable set `A` is `exp (-μ A)`. -/
@[expose]
def HasPoissonVoidProbabilities
    (μ : BoundedlyFiniteMeasure E) (P : ProbabilityMeasure Ω) (X : Ω → Measure E) : Prop :=
  ∀ ⦃A : Set E⦄, MeasurableSet A → Bornology.IsBounded A →
    (P : Measure Ω) {ω | X ω A = 0} =
      ENNReal.ofReal (Real.exp (-(((μ : Measure E) A).toReal)))

namespace PoissonPointProcess

/-- For a boundedly finite intensity `μ` that vanishes on singletons, the void
characterization is the proposition that a random measure `X` with almost surely
count-valued evaluations on each measurable set is a Poisson point process exactly
when it has no double points and has the Poisson void probabilities on bounded
measurable sets. -/
@[expose]
def voidCharacterizationStatement
    (μ : BoundedlyFiniteMeasure E) [MeasureTheory.NullSingletonClass (μ : Measure E)]
    (P : ProbabilityMeasure Ω) (X : Ω → Measure E) : Prop :=
  IsRandomMeasure P X →
    HasCountValuedEvaluations P X →
      (IsPoissonPointProcess (μ : Measure E) P X ↔
        HasNoDoublePoints P X ∧ HasPoissonVoidProbabilities μ P X)

/-- The void characterization proposition unfolds to the equivalence between the Poisson
point-process property and the conjunction of no double points and Poisson void probabilities,
conditional on random-measure measurability, local finiteness, and count-valued evaluations. -/
theorem voidCharacterizationStatement_iff
    (μ : BoundedlyFiniteMeasure E) [MeasureTheory.NullSingletonClass (μ : Measure E)]
    (P : ProbabilityMeasure Ω) (X : Ω → Measure E) :
    voidCharacterizationStatement μ P X ↔
      (IsRandomMeasure P X →
        HasCountValuedEvaluations P X →
          (IsPoissonPointProcess (μ : Measure E) P X ↔
            HasNoDoublePoints P X ∧ HasPoissonVoidProbabilities μ P X)) :=
  Iff.rfl

end PoissonPointProcess

end ProbabilityTheory
