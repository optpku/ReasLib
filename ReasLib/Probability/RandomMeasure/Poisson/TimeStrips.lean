/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Lebesgue.NNReal
public import ReasLib.Probability.Distributions.LevyKhinchin
public import ReasLib.Probability.RandomMeasure.Poisson.Laplace
public import ReasLib.Probability.RandomMeasure.Law
import ReasLib.Probability.Independence.Blocks
import ReasLib.Probability.Independence.EventClasses
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Tactic.Choose
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Time strips of a Poisson point process

For a Poisson point process with intensity `ν` times Lebesgue measure, restricting to
times in `(s, t]` and projecting onto the first coordinate gives a Poisson point process
with intensity `(t - s) • ν`. Equal-length strips give identically distributed random
measures, and successive strips along a monotone sequence of times give independent
random measures.

Integrating the first coordinate over a strip gives the sum of its jump sizes. The
module gives its Laplace transform and relates its almost sure finiteness to the
integrability of the jump size truncated at one against the scaled intensity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory
open scoped ENNReal Topology NNReal

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The first-coordinate image of the Poisson points whose time
coordinate lies in `(s, t]`. -/
@[expose]
def stripFirstCoordinate
    (X : Ω → Measure (NNReal × NNReal)) (s t : NNReal) : Ω → Measure NNReal :=
  fun ω ↦ Measure.map Prod.fst ((X ω).restrict (Set.univ ×ˢ Set.Ioc s t))

/-- Evaluating the strip image on a measurable set is the same as
evaluating the source random measure on the corresponding product strip. -/
theorem stripFirstCoordinate_apply
    (X : Ω → Measure (NNReal × NNReal)) (s t : NNReal) (ω : Ω)
    {A : Set NNReal} (hA : MeasurableSet A) :
    stripFirstCoordinate X s t ω A = X ω (A ×ˢ Set.Ioc s t) := by
  -- unfold the pushforward/restriction definition and rewrite the preimage of `A`
  -- under `Prod.fst` as the product strip with time window `(s, t]`.
  unfold stripFirstCoordinate
  rw [Measure.map_apply measurable_fst hA]
  rw [Measure.restrict_apply (measurable_fst hA)]
  have hpreimage :
      Prod.fst ⁻¹' A ∩ (Set.univ ×ˢ Set.Ioc s t) = A ×ˢ Set.Ioc s t := by
    ext z
    simp
  rw [hpreimage]

/-- The source intensity of a measurable product strip factors into the
spatial mass and the interval length. -/
theorem stripFirstCoordinate_intensity_apply
    (ν : Measure NNReal) {s t : NNReal} (hst : s ≤ t) {A : Set NNReal} :
    (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t) =
      ν A * (((t - s : NNReal) : ℝ≥0∞)) := by
  -- evaluate the product measure on the measurable rectangle and rewrite the
  -- Lebesgue factor by the interval-length formula on `NNReal`.
  simpa [MeasureTheory.nnrealLebesgue_Ioc s t hst] using
    (Measure.prod_prod ν MeasureTheory.nnrealLebesgue A (Set.Ioc s t))

/-- Restricting the source Poisson point process to one time strip and
then projecting to the first coordinate preserves independent increments. -/
theorem stripFirstCoordinate_hasIndependentIncrements
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    (s t : NNReal) :
    HasIndependentIncrements P (stripFirstCoordinate X s t) := by
  intro n A hA hdisj
  have hprodDisj :
      Pairwise
        (fun i j ↦ Disjoint (A i ×ˢ Set.Ioc s t) (A j ×ˢ Set.Ioc s t)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    intro z hz_i hz_j
    exact Set.disjoint_left.mp (hdisj hij) hz_i.1 hz_j.1
  have hsource :
      iIndepFun
        (fun i ω ↦ X ω (A i ×ˢ Set.Ioc s t))
        (P : Measure Ω) :=
    hX.2.1 n (fun i ↦ A i ×ˢ Set.Ioc s t)
      (fun i ↦ (hA i).prod measurableSet_Ioc) hprodDisj
  -- each strip-image evaluation is definitionally the corresponding source
  -- evaluation on the product strip.
  refine hsource.congr ?_
  intro i
  exact Filter.Eventually.of_forall fun ω ↦
    (stripFirstCoordinate_apply X s t ω (hA i)).symm

/-- Measurable-set evaluations of adjacent strips along a monotone time grid form an
independent family by evaluation on pairwise disjoint product strips. -/
theorem stripFirstCoordinate_eval_iIndepFun_of_monotoneTimes
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {n : ℕ} (τ : Fin (n + 1) → NNReal) (hτ : Monotone τ)
    (A : Fin n → Set NNReal) (hA : ∀ i, MeasurableSet (A i)) :
    iIndepFun
      (fun i ω ↦ stripFirstCoordinate X (τ i.castSucc) (τ i.succ) ω (A i))
      (P : Measure Ω) := by
  let B : Fin n → Set (NNReal × NNReal) := fun i ↦
    A i ×ˢ Set.Ioc (τ i.castSucc) (τ i.succ)
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    exact (hA i).prod measurableSet_Ioc
  have hB_disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij_lt | hij_lt
    · refine Set.disjoint_left.2 ?_
      intro z hz_i hz_j
      have hle :
          τ i.succ ≤ τ j.castSucc := by
        exact hτ (show i.succ ≤ j.castSucc by exact Fin.succ_le_castSucc_iff.mpr (Nat.succ_le_of_lt hij_lt))
      exact (Set.Ioc_disjoint_Ioc_of_le hle).le_bot ⟨hz_i.2, hz_j.2⟩
    · refine Set.disjoint_left.2 ?_
      intro z hz_i hz_j
      have hle :
          τ j.succ ≤ τ i.castSucc := by
        exact hτ (show j.succ ≤ i.castSucc by exact Fin.succ_le_castSucc_iff.mpr (Nat.succ_le_of_lt hij_lt))
      exact (Set.Ioc_disjoint_Ioc_of_le hle).le_bot ⟨hz_j.2, hz_i.2⟩
  have hsource :
      iIndepFun (fun i ω ↦ X ω (B i)) (P : Measure Ω) :=
    hX.2.1 _ B hB hB_disj
  -- each strip evaluation is exactly the corresponding source PPP count on the
  -- product rectangle `A i ×ˢ (τ i, τ (i + 1)]`.
  refine hsource.congr ?_
  intro i
  exact Filter.Eventually.of_forall fun ω ↦
    (stripFirstCoordinate_apply X (τ i.castSucc) (τ i.succ) ω (hA i)).symm

/-- Whenever the source PPP assigns a Poisson law to the product strip
`A ×ˢ (s, t]`, the corresponding first-coordinate strip count inherits that law verbatim. -/
theorem stripFirstCoordinate_hasLaw_of_ne_top
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {s t : NNReal} {A : Set NNReal}
    (hA : MeasurableSet A)
    (hrect_bdd : Bornology.IsBounded (A ×ˢ Set.Ioc s t))
    (hrect_ne_top : (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t) ≠ ∞) :
    HasLaw
      (fun ω ↦ stripFirstCoordinate X s t ω A)
      (Measure.map
        (fun n : ℕ ↦ (n : ENNReal))
        (poissonMeasure (((ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t)).toNNReal)))
      (P : Measure Ω) := by
  have hrectLaw :
      HasLaw
        (fun ω ↦ X ω (A ×ˢ Set.Ioc s t))
        (Measure.map
          (fun n : ℕ ↦ (n : ENNReal))
          (poissonMeasure (((ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t)).toNNReal)))
        (P : Measure Ω) := by
    exact hX.2.2.2 (hA.prod measurableSet_Ioc) hrect_bdd hrect_ne_top
  -- rewrite the observed variable to the strip image and normalize the rectangle
  -- intensity with the product-measure computation.
  simpa using
    (HasLaw.congr hrectLaw <| Filter.Eventually.of_forall fun ω ↦
      stripFirstCoordinate_apply X s t ω hA)

/-- The strip-first-coordinate random measure is measurable as a
`Measure NNReal`-valued map. -/
theorem stripFirstCoordinate_measurable
    (X : Ω → Measure (NNReal × NNReal)) (hX : Measurable X) (s t : NNReal) :
    Measurable (stripFirstCoordinate X s t) := by
  have hrestrict :
      Measurable
        (fun μ : Measure (NNReal × NNReal) ↦
          μ.restrict (Set.univ ×ˢ Set.Ioc s t)) := by
    -- measurable-set evaluation of the restricted measure is evaluation on the
    -- corresponding intersection with the fixed product strip.
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simpa [Measure.restrict_apply, hA, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
      (Measure.measurable_coe (hA.inter (MeasurableSet.univ.prod measurableSet_Ioc)))
  -- `stripFirstCoordinate` is the composition of the source random measure with
  -- restriction to the time strip and then the measurable first-coordinate pushforward.
  exact (Measure.measurable_map Prod.fst measurable_fst).comp (hrestrict.comp hX)

/-- The `toNNReal` strip integral is measurable in the sample point. -/
theorem stripPoissonIntegral_toNNReal_measurable
    (X : Ω → Measure (NNReal × NNReal)) (hX : Measurable X) (s t : NNReal) :
    Measurable
      (fun ω ↦ ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω).toNNReal)) := by
  have hlintegral :
      Measurable (fun ω ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) := by
    exact
      (Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp
        (stripFirstCoordinate_measurable X hX s t)
  -- the scalar strip integral is measurable before and after applying
  -- `ENNReal.toNNReal`.
  exact ENNReal.measurable_toNNReal.comp hlintegral

/-- Projecting a Poisson point process restricted to a fixed time strip gives a random measure. -/
theorem stripFirstCoordinate_isRandomMeasure
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    (s t : NNReal) :
    IsRandomMeasure P (stripFirstCoordinate X s t) := by
  refine ⟨stripFirstCoordinate_measurable X hX.1.measurable s t, ?_⟩
  -- local finiteness is preserved by restricting the source measure to the strip
  -- and then controlling compact first-coordinate neighborhoods by compact source rectangles.
  filter_upwards [hX.1.ae_isLocallyFiniteMeasure] with ω hω
  refine ⟨fun x ↦ ?_⟩
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  have happly :
      stripFirstCoordinate X s t ω (Metric.closedBall x 1) =
        X ω (Metric.closedBall x 1 ×ˢ Set.Ioc s t) := by
    exact
      stripFirstCoordinate_apply X s t ω Metric.isClosed_closedBall.measurableSet
  have hsubset :
      Metric.closedBall x 1 ×ˢ Set.Ioc s t ⊆
        Metric.closedBall x 1 ×ˢ Set.Icc s t := by
    intro z hz
    exact ⟨hz.1, ⟨le_of_lt hz.2.1, hz.2.2⟩⟩
  have hfinite :
      X ω (Metric.closedBall x 1 ×ˢ Set.Icc s t) < ∞ := by
    exact @IsCompact.measure_lt_top _ _ _ (X ω)
      (@isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure _ _ _ (X ω) hω) _
      ((isCompact_closedBall x 1).prod isCompact_Icc)
  rw [happly]
  exact lt_of_le_of_lt (measure_mono hsubset) hfinite

/-- The first-coordinate projection of a Poisson point process restricted to an ordered time
strip is a Poisson point process with intensity scaled by the length of the strip. -/
theorem stripFirstCoordinate_isPoissonPointProcess
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {s t : NNReal} (hst : s ≤ t) :
    IsPoissonPointProcess (((t - s : NNReal) : ENNReal) • ν) P
      (stripFirstCoordinate X s t) := by
  apply (isPoissonPointProcess_iff _ _ _).2
  have hν := isLocallyFiniteMeasure_of_prod_nnrealLebesgue ν hX.2.2.1
  refine ⟨stripFirstCoordinate_isRandomMeasure P ν X hX s t,
    stripFirstCoordinate_hasIndependentIncrements P ν X hX s t, ?_, ?_⟩
  · -- the strip intensity is just a finite scalar multiple of `ν`, so local
    -- finiteness is inherited from the base Lévy measure.
    exact @isLocallyFiniteMeasureSMulNNReal _ _ _ ν hν (t - s)
  · intro A hA hA_bdd hscaled_ne_top
    have hIoc_bdd : Bornology.IsBounded (Set.Ioc s t) := by
      exact Bornology.IsBounded.subset (Metric.isBounded_Icc s t) Set.Ioc_subset_Icc_self
    have hrect_bdd : Bornology.IsBounded (A ×ˢ Set.Ioc s t) := hA_bdd.prod hIoc_bdd
    have hparam :
        (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t) =
          ((((t - s : NNReal) : ENNReal) • ν) A) := by
      rw [stripFirstCoordinate_intensity_apply ν hst, Measure.smul_apply, smul_eq_mul, mul_comm]
    have hrect_ne_top : (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t) ≠ ∞ := by
      rwa [hparam]
    rw [← hparam]
    exact stripFirstCoordinate_hasLaw_of_ne_top P ν X hX hA hrect_bdd hrect_ne_top

/-- Equal-length time strips induce identically distributed
first-coordinate image random measures. -/
theorem stripFirstCoordinate_identDistrib_of_sameLength
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {s t s' t' : NNReal} (hst : s ≤ t) (hst' : s' ≤ t')
    (hlen : t - s = t' - s') :
    IdentDistrib (stripFirstCoordinate X s t) (stripFirstCoordinate X s' t')
      (P : Measure Ω) (P : Measure Ω) := by
  have hcompact := @isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure _ _ _ _ hX.2.2.1
  refine identDistrib_of_bounded_eval_identDistrib_of_independentIncrements
    (stripFirstCoordinate_isRandomMeasure P ν X hX s t)
    (stripFirstCoordinate_isRandomMeasure P ν X hX s' t')
    (stripFirstCoordinate_hasIndependentIncrements P ν X hX s t)
    (stripFirstCoordinate_hasIndependentIncrements P ν X hX s' t')
    ?_
  intro A hA hA_bdd
  have hIoc_bdd : Bornology.IsBounded (Set.Ioc s t) := by
    exact Bornology.IsBounded.subset (Metric.isBounded_Icc s t) Set.Ioc_subset_Icc_self
  have hIoc'_bdd : Bornology.IsBounded (Set.Ioc s' t') := by
    exact Bornology.IsBounded.subset (Metric.isBounded_Icc s' t') Set.Ioc_subset_Icc_self
  have hrect_bdd : Bornology.IsBounded (A ×ˢ Set.Ioc s t) := hA_bdd.prod hIoc_bdd
  have hrect'_bdd : Bornology.IsBounded (A ×ˢ Set.Ioc s' t') := hA_bdd.prod hIoc'_bdd
  have hrect_ne_top : (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t) ≠ ∞ := by
    have hrect_lt_top : (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t) < ∞ := @Bornology.IsBounded.measure_lt_top _ _ _ _ _ hcompact _ hrect_bdd
    exact ne_of_lt hrect_lt_top
  have hrect'_ne_top : (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s' t') ≠ ∞ := by
    have hrect'_lt_top : (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s' t') < ∞ :=
      @Bornology.IsBounded.measure_lt_top _ _ _ _ _ hcompact _ hrect'_bdd
    exact ne_of_lt hrect'_lt_top
  have hparam :
      (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t) =
        (ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s' t') := by
    rw [stripFirstCoordinate_intensity_apply ν hst, stripFirstCoordinate_intensity_apply ν hst']
    simpa [hlen]
  have hLaw :
      HasLaw
        (fun ω ↦ stripFirstCoordinate X s t ω A)
        (Measure.map
          (fun n : ℕ ↦ (n : ENNReal))
          (poissonMeasure (((ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t)).toNNReal)))
        (P : Measure Ω) :=
    stripFirstCoordinate_hasLaw_of_ne_top P ν X hX hA hrect_bdd hrect_ne_top
  have hLaw' :
      HasLaw
        (fun ω ↦ stripFirstCoordinate X s' t' ω A)
        (Measure.map
          (fun n : ℕ ↦ (n : ENNReal))
          (poissonMeasure (((ν.prod MeasureTheory.nnrealLebesgue) (A ×ˢ Set.Ioc s t)).toNNReal)))
        (P : Measure Ω) := by
    rw [hparam]
    exact stripFirstCoordinate_hasLaw_of_ne_top P ν X hX hA hrect'_bdd hrect'_ne_top
  -- bounded evaluations on equal-length strips share the same Poisson parameter,
  -- so law determination upgrades the matching one-dimensional marginals to the full measure law.
  exact hLaw.identDistrib hLaw'

/-- Equal-length strips have the same strip-integral law after
postcomposing the random-measure law by `μ ↦ ∫ x ∂μ`. -/
theorem stripPoissonIntegral_identDistrib_of_sameLength
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {s t s' t' : NNReal} (hst : s ≤ t) (hst' : s' ≤ t')
    (hlen : t - s = t' - s') :
    IdentDistrib
      (fun ω ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω)
      (fun ω ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s' t' ω)
      (P : Measure Ω) (P : Measure Ω) := by
  let integrateFirstCoordinate : Measure NNReal → ENNReal := fun ξ ↦ ∫⁻ x, (x : ENNReal) ∂ ξ
  have hintegrate_meas : Measurable integrateFirstCoordinate :=
    Measure.measurable_lintegral measurable_coe_nnreal_ennreal
  -- once the strip random measures have the same law, the strip integrals inherit
  -- the same law by measurable postcomposition.
  exact
    (stripFirstCoordinate_identDistrib_of_sameLength P ν X hX hst hst' hlen).comp
      hintegrate_meas

/-- The strip integral over `(s, t]` is the original two-dimensional
Poisson integral with the corresponding time indicator. -/
theorem lintegral_stripFirstCoordinate
    (X : Ω → Measure (NNReal × NNReal)) (s t : NNReal) (ω : Ω) :
    ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω =
      ∫⁻ z : NNReal × NNReal,
        (z.1 : ENNReal) *
          Set.indicator (Set.Ioc s t) (fun _ ↦ (1 : ENNReal)) z.2 ∂ X ω := by
  -- push the strip-restricted measure forward along `Prod.fst`, then rewrite the
  -- restricted integral as the original integrand multiplied by the strip indicator.
  unfold stripFirstCoordinate
  rw [MeasureTheory.lintegral_map measurable_coe_nnreal_ennreal measurable_fst]
  rw [← MeasureTheory.lintegral_indicator
    (MeasurableSet.univ.prod measurableSet_Ioc)]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [Set.indicator]

/-- The strip integral is finite with positive probability iff it is
finite almost surely iff the scaled Lévy measure satisfies the truncated first-moment integrability condition. -/
theorem stripPoissonIntegral_finite_tfae
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {s t : NNReal} (hst : s ≤ t) :
    List.TFAE
      [ 0 < (P : Measure Ω)
            {ω | (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞}
      , (P : Measure Ω)
          {ω | (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞} = 1
      , Integrable
          (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ))
          ((((t - s : NNReal) : ENNReal) • ν))
      ] := by
  exact PoissonPointProcess.pointIntegral_finite_tfae (stripFirstCoordinate_isPoissonPointProcess P ν X hX hst)

/-- The strip integral over `(s, t]` satisfies the same Laplace
transform formula as the one-dimensional Poisson integral with scaled intensity
`((t - s) • ν)`. -/
theorem stripPoissonIntegral_laplaceFormula
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {s t : NNReal} (hst : s ≤ t)
    (hfinite :
      (P : Measure Ω)
        {ω | (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞} = 1) :
    ∀ u : NNReal,
      ∫ ω,
          Real.exp
            (-((u : ℝ) * (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω).toReal))
        ∂(P : Measure Ω) =
        Real.exp
          (∫ x : NNReal, (Real.exp (-((u : ℝ) * (x : ℝ))) - 1)
            ∂ ((((t - s : NNReal) : ENNReal) • ν))) := by
  exact PoissonPointProcess.pointIntegral_laplaceFormula (stripFirstCoordinate_isPoissonPointProcess P ν X hX hst) hfinite

/-- The strip integral is almost surely finite because the scaled Lévy
measure inherits the truncated first-moment condition from `ν`. -/
theorem stripPoissonIntegral_ae_lt_top
    (μ : ProbabilityMeasure NNReal) (α : NNReal) (ν : Measure NNReal)
    (hν : ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν)
    (P : ProbabilityMeasure Ω) (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) {s t : NNReal} (hst : s ≤ t) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞ := by
  have hscaled :
      Integrable
        (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ))
        ((((t - s : NNReal) : ENNReal) • ν)) := by
    exact hν.2.1.smul_measure (by simp)
  have hmeas :
      MeasurableSet {ω | (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞} := by
    have hY_meas :
        Measurable (fun ω ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) := by
      exact (Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp
          (stripFirstCoordinate_measurable X hX.1.measurable s t)
    exact measurableSet_lt hY_meas measurable_const
  have hfinite :
      (P : Measure Ω) {ω | (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞} = 1 :=
    ((stripPoissonIntegral_finite_tfae P ν X hX hst).out 3 2).mp hscaled
  -- convert the probability-one statement into the corresponding almost-sure event.
  exact (mem_ae_iff_prob_eq_one hmeas).2 hfinite

/-- Measurable-set evaluations on a finite monotone time grid have the product of their
marginal laws. -/
theorem stripFirstCoordinate_eval_map_eq_pi_of_monotoneTimes
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {n : ℕ} (τ : Fin (n + 1) → NNReal) (hτ : Monotone τ)
    (A : Fin n → Set NNReal) (hA : ∀ i, MeasurableSet (A i)) :
    Measure.map
      (fun ω ↦ fun i : Fin n ↦
        stripFirstCoordinate X (τ i.castSucc) (τ i.succ) ω (A i))
      (P : Measure Ω) =
      Measure.pi
        (fun i : Fin n ↦
          Measure.map
            (fun ω ↦ stripFirstCoordinate X (τ i.castSucc) (τ i.succ) ω (A i))
            (P : Measure Ω)) := by
  have hIndep :
      iIndepFun
        (fun i ω ↦ stripFirstCoordinate X (τ i.castSucc) (τ i.succ) ω (A i))
        (P : Measure Ω) :=
    stripFirstCoordinate_eval_iIndepFun_of_monotoneTimes P ν X hX τ hτ A hA
  have hMeas :
      ∀ i : Fin n,
        AEMeasurable
          (fun ω ↦ stripFirstCoordinate X (τ i.castSucc) (τ i.succ) ω (A i))
          (P : Measure Ω) := by
    intro i
    -- each scalar bounded evaluation is a measurable postcomposition of the
    -- strip random measure with ordinary measurable-set evaluation.
    exact
      ((Measure.measurable_coe (hA i)).comp
        (stripFirstCoordinate_measurable X hX.1.measurable (τ i.castSucc) (τ i.succ))).aemeasurable
  -- the existing scalar `iIndepFun` owner is equivalent to the finite-prefix
  -- product-law identity of the tuple map.
  exact (iIndepFun_iff_map_fun_eq_pi_map hMeas).1 hIndep

/-- Measurable subsets of `NNReal`, packaged as coordinate indices for
measure evaluations. -/
private abbrev MeasurableSetNNReal :=
  {A : Set NNReal // MeasurableSet A}

/-- The full measurable-set evaluation family on `Measure NNReal`. -/
private def measureMeasurableSetEvaluationFamily :
    Measure NNReal → MeasurableSetNNReal → ENNReal :=
  fun μ A ↦ μ A.1

/-- The measurable-set evaluation family on `Measure NNReal` is
coordinatewise measurable. -/
private theorem measurable_measureMeasurableSetEvaluationFamily :
    Measurable (measureMeasurableSetEvaluationFamily) := by
  -- each coordinate is an ordinary measurable-set evaluation map on `Measure NNReal`.
  exact Measurable.of_eval fun A ↦ Measure.measurable_coe A.2

/-- The Giry measurable space on `Measure NNReal` is generated by the
measurable-set evaluation family. -/
private theorem measureMeasurableSpace_eq_comap_measurableSetEvaluationFamily :
    (inferInstance : MeasurableSpace (Measure NNReal)) =
      MeasurableSpace.comap
        measureMeasurableSetEvaluationFamily
        (inferInstance : MeasurableSpace (MeasurableSetNNReal → ENNReal)) := by
  have hFamilyMeas :
      Measurable measureMeasurableSetEvaluationFamily :=
    measurable_measureMeasurableSetEvaluationFamily
  refine le_antisymm ?_ hFamilyMeas.comap_le
  rw [show (inferInstance : MeasurableSpace (Measure NNReal)) =
      ⨆ (A : Set NNReal) (_ : MeasurableSet A), (borel ENNReal).comap (fun μ : Measure NNReal ↦ μ A) by
        rfl]
  refine iSup₂_le ?_
  intro A hA
  refine MeasurableSpace.comap_le_iff_le_map.2 ?_
  let A' : MeasurableSetNNReal := ⟨A, hA⟩
  have hSelf :
      @Measurable (Measure NNReal) (MeasurableSetNNReal → ENNReal)
        (MeasurableSpace.comap
          measureMeasurableSetEvaluationFamily
          (inferInstance : MeasurableSpace (MeasurableSetNNReal → ENNReal)))
        (inferInstance : MeasurableSpace (MeasurableSetNNReal → ENNReal))
        measureMeasurableSetEvaluationFamily :=
    Measurable.of_comap_le le_rfl
  -- evaluation on a fixed measurable set is one coordinate of the full evaluation
  -- family, so it is measurable for the pulled-back sigma-algebra.
  exact (measurable_pi_apply A').comp hSelf

/-- A probability measure on a pullback product sigma-algebra is
determined by its pushforward along the full coordinate family. -/
private theorem probabilityMeasureEqOfMapEqOfComapPi
    {Ω' : Type*} {ι : Type*} {α : ι → Type*} [mΩ' : MeasurableSpace Ω']
    [∀ i, MeasurableSpace (α i)] {P Q : ProbabilityMeasure Ω'} {X : Ω' → ∀ i, α i}
    (hX :
      mΩ' =
        MeasurableSpace.comap X (inferInstance : MeasurableSpace ((i : ι) → α i)))
    (hmap : (P : Measure Ω').map X = (Q : Measure Ω').map X) :
    P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  have hXm : Measurable X := by
    exact Measurable.of_comap_le (by simpa [hX])
  let G : Set (Set Ω') := Set.preimage X '' measurableCylinders α
  have hgen : mΩ' = MeasurableSpace.generateFrom G := by
    -- the domain sigma-algebra is the pullback of the cylinder generator.
    calc
      mΩ' = MeasurableSpace.comap X (inferInstance : MeasurableSpace ((i : ι) → α i)) := hX
      _ = MeasurableSpace.comap X (MeasurableSpace.generateFrom (measurableCylinders α)) := by
            rw [generateFrom_measurableCylinders]
      _ = MeasurableSpace.generateFrom G := by
            rw [MeasurableSpace.comap_generateFrom]
  have hG : IsPiSystem G := by
    have hmc : IsPiSystem (measurableCylinders α) := by
      simpa using
        (isPiSystem_measurableCylinders : IsPiSystem (measurableCylinders α))
    intro s hs t ht hst
    rcases hs with ⟨u, hu, rfl⟩
    rcases ht with ⟨v, hv, rfl⟩
    have huv_nonempty : (u ∩ v).Nonempty := by
      rcases hst with ⟨ω, hωu, hωv⟩
      exact ⟨X ω, hωu, hωv⟩
    refine ⟨u ∩ v, hmc u hu v hv huv_nonempty, ?_⟩
    ext ω
    rfl
  refine ext_of_generate_finite G hgen hG ?_ ?_
  · intro s hs
    rcases hs with ⟨u, hu, rfl⟩
    have hu_meas : MeasurableSet u := MeasurableSet.of_mem_measurableCylinders hu
    rw [← Measure.map_apply hXm hu_meas, hmap, Measure.map_apply hXm hu_meas]
  · simp

/-- Finite tuples of `Measure NNReal` are measurable through the full
coordinatewise evaluation family. -/
private theorem measurePiMeasurableSpace_eq_comap_measureMeasurableSetEvaluationFamily
    {n : ℕ} :
    (inferInstance : MeasurableSpace (Fin n → Measure NNReal)) =
      MeasurableSpace.comap
        (fun ξ (i : Fin n) ↦ measureMeasurableSetEvaluationFamily (ξ i))
        (inferInstance : MeasurableSpace (Fin n → MeasurableSetNNReal → ENNReal)) := by
  let F : (Fin n → Measure NNReal) → Fin n → MeasurableSetNNReal → ENNReal := fun ξ i ↦
    measureMeasurableSetEvaluationFamily (ξ i)
  have hFmeas : Measurable F := by
    -- each outer coordinate is the measurable evaluation family composed with the
    -- corresponding tuple projection.
    refine Measurable.of_eval fun i ↦ ?_
    exact measurable_measureMeasurableSetEvaluationFamily.comp (measurable_pi_apply i)
  refine le_antisymm ?_ hFmeas.comap_le
  rw [show (inferInstance : MeasurableSpace (Fin n → Measure NNReal)) =
      ⨆ i : Fin n,
        MeasurableSpace.comap
          (fun ξ : Fin n → Measure NNReal ↦ ξ i)
          (inferInstance : MeasurableSpace (Measure NNReal)) by
        rfl]
  refine iSup_le fun i ↦ ?_
  rw [measureMeasurableSpace_eq_comap_measurableSetEvaluationFamily, MeasurableSpace.comap_comp]
  exact (MeasurableSpace.comap_le_comap_pi
      (g := fun i : Fin n ↦ fun ξ : Fin n → Measure NNReal ↦
        measureMeasurableSetEvaluationFamily (ξ i)) i)

/-- Disjoint evaluations of a Poisson point process are independent for any finite index type. -/
private theorem poissonPointProcess_iIndepFun_of_finite_pairwiseDisjoint
    {α : Type*} [Fintype α]
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    (B : α → Set (NNReal × NNReal))
    (hB : ∀ a, MeasurableSet (B a))
    (hB_disj : Pairwise (fun a b ↦ Disjoint (B a) (B b))) :
    iIndepFun (fun a ω ↦ X ω (B a)) (P : Measure Ω) := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hFin :
      iIndepFun (fun k ω ↦ X ω (B (e k))) (P : Measure Ω) := by
    refine hX.2.1 _ (fun k ↦ B (e k)) (fun k ↦ hB (e k)) ?_
    intro i j hij
    exact hB_disj (e.injective.ne hij)
  -- `Fin (card α)` and `α` carry the same finite family, so surjective reindexing
  -- transports the source PPP product law to the target index type.
  simpa [e] using hFin.of_precomp e.surjective

/-- The membership-pattern cell of a finite measurable-set family
records exactly which sets contain a point. -/
private def membershipPatternCell {m : ℕ} (As : Fin m → MeasurableSetNNReal)
    (s : Finset (Fin m)) : Set NNReal :=
  {x | ∀ i, x ∈ (As i).1 ↔ i ∈ s}

/-- Every measurable-set membership-pattern cell is measurable. -/
private theorem measurableSet_membershipPatternCell {m : ℕ}
    (As : Fin m → MeasurableSetNNReal) (s : Finset (Fin m)) :
    MeasurableSet (membershipPatternCell As s) := by
  have hrepr :
      membershipPatternCell As s =
        ⋂ i, if i ∈ s then (As i).1 else ((As i).1)ᶜ := by
    ext x
    constructor
    · intro hx
      simp only [Set.mem_iInter]
      intro i
      by_cases hi : i ∈ s
      · simpa [hi] using (hx i).2 hi
      · have hnotin : x ∉ (As i).1 := by
          intro hxi
          exact hi ((hx i).1 hxi)
        simpa [hi, Set.mem_compl_iff, hnotin]
    · intro hx
      have hx' : ∀ i, x ∈ if i ∈ s then (As i).1 else ((As i).1)ᶜ := by
        simpa [Set.mem_iInter] using hx
      intro i
      constructor
      · intro hxi
        by_cases hi : i ∈ s
        · exact hi
        · have hcompl : x ∈ ((As i).1)ᶜ := by
            simpa [hi] using hx' i
          exact False.elim (hcompl hxi)
      · intro hi
        simpa [hi] using hx' i
  -- the cell is a finite intersection of measurable sets and complements.
  rw [hrepr]
  exact MeasurableSet.iInter fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [hi] using (As i).2
    · simpa [hi] using (As i).2.compl

/-- Distinct membership patterns define disjoint measurable cells. -/
private theorem disjoint_membershipPatternCell {m : ℕ}
    (As : Fin m → MeasurableSetNNReal) {s t : Finset (Fin m)} (hst : s ≠ t) :
    Disjoint (membershipPatternCell As s) (membershipPatternCell As t) := by
  -- a common point would force the same membership pattern twice.
  refine Set.disjoint_left.2 fun x hsx htx ↦ ?_
  apply hst
  ext i
  constructor
  · intro hi
    exact (htx i).1 ((hsx i).2 hi)
  · intro hi
    exact (hsx i).1 ((htx i).2 hi)

/-- Any finite measurable-set tuple factors through the disjoint tuple
of its nonempty membership-pattern cells. -/
private theorem measurableSetTupleFactorsThroughPatternCells {m : ℕ}
    (As : Fin m → MeasurableSetNNReal) :
    ∃ k : ℕ, ∃ Bs : Fin k → MeasurableSetNNReal,
      Pairwise (fun i j ↦ Disjoint ((Bs i).1 : Set NNReal) ((Bs j).1 : Set NNReal)) ∧
      ∃ collapse : (Fin k → ENNReal) → Fin m → ENNReal,
        Measurable collapse ∧
        ∀ μ : Measure NNReal,
          (fun i ↦ μ ((As i).1)) =
            collapse (fun j ↦ μ ((Bs j).1)) :=
by
  classical
  let e : Fin (Fintype.card (Finset (Fin m))) ≃ Finset (Fin m) :=
    (Fintype.equivFin (Finset (Fin m))).symm
  let Bs : Fin (Fintype.card (Finset (Fin m))) → MeasurableSetNNReal := fun j ↦
    ⟨membershipPatternCell As (e j), measurableSet_membershipPatternCell As (e j)⟩
  let collapse :
      (Fin (Fintype.card (Finset (Fin m))) → ENNReal) → Fin m → ENNReal := fun y i ↦
        let S : Finset (Fin (Fintype.card (Finset (Fin m)))) :=
          Finset.univ.filter (fun j ↦ i ∈ e j)
        ;
        S.sum y
  refine ⟨_, Bs, ?_, collapse, ?_, ?_⟩
  · intro i j hij
    exact disjoint_membershipPatternCell As (e.injective.ne hij)
  · -- each output coordinate is a finite sum of measurable coordinate projections.
    refine Measurable.of_eval fun i ↦ ?_
    exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  · intro μ
    funext i
    let S : Finset (Fin (Fintype.card (Finset (Fin m)))) :=
      Finset.univ.filter (fun j ↦ i ∈ e j)
    have hUnion :
        (As i).1 = ⋃ j ∈ S, ((Bs j).1 : Set NNReal) := by
      ext x
      constructor
      · intro hx
        let sx : Finset (Fin m) := Finset.univ.filter (fun j ↦ x ∈ (As j).1)
        have hsx_mem : x ∈ membershipPatternCell As sx := by
          intro j
          simp [sx]
        have hi : i ∈ sx := by
          simpa [sx] using hx
        refine Set.mem_iUnion.2 ⟨e.symm sx, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
        · simpa [S, sx] using hi
        · simpa [Bs, sx] using hsx_mem
      · intro hx
        rcases Set.mem_iUnion.1 hx with ⟨j, hx⟩
        rcases Set.mem_iUnion.1 hx with ⟨hjS, hxj⟩
        exact (hxj i).2 (by simpa [S] using hjS)
    have hS_disj :
        Set.PairwiseDisjoint (S : Set (Fin (Fintype.card (Finset (Fin m)))))
          (fun j ↦ ((Bs j).1 : Set NNReal)) := by
      intro j hj k hk hjk
      exact (disjoint_membershipPatternCell As (show e j ≠ e k from fun h ↦ hjk (e.injective h)))
    -- each original measurable set is the disjoint union of the membership-pattern
    -- cells that contain its index, so its measure is the corresponding finite sum of cell masses.
    rw [hUnion, MeasureTheory.measure_biUnion_finset hS_disj (fun j _ ↦ (Bs j).2)]

/-- A Sigma-indexed independent family can be regrouped into an outer
family of dependent function-valued random variables. -/
private theorem groupedCellCount_iIndepFun_of_flattened
    (P : ProbabilityMeasure Ω)
    {I : Type*} [Fintype I] {κ : I → Type*} [∀ i, Fintype (κ i)]
    {β : (p : (i : I) × κ i) → Type*} [∀ p, MeasurableSpace (β p)]
    (Y : (p : (i : I) × κ i) → Ω → β p)
    (hY : ∀ p, Measurable (Y p))
    (hFlat : iIndepFun Y (P : Measure Ω)) :
    iIndepFun (fun i ω ↦ fun (u : κ i) ↦ Y ⟨i, u⟩ ω) (P : Measure Ω) := by
  let blocks (i : I) : Set ((p : I) × κ p) := Set.range (Sigma.mk i)
  have hdisjoint : Pairwise (fun i j ↦ Disjoint (blocks i) (blocks j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro p ⟨u, rfl⟩ ⟨v, hv⟩
    exact hij (congrArg Sigma.fst hv).symm
  let index (i : I) (u : κ i) : blocks i := ⟨⟨i, u⟩, ⟨u, rfl⟩⟩
  have hGrouped := iIndepFun_block_of_pairwise_disjoint_blocks
    (P : Measure Ω) Y blocks hdisjoint hFlat hY
  exact hGrouped.comp (fun i f u ↦ f (index i u))
    (fun i ↦ Measurable.of_eval fun u ↦ measurable_pi_apply (index i u))

/-- After flattening the pattern cells inside each strip block, the
resulting space-time rectangles are pairwise disjoint. -/
private theorem stripPatternRectangles_pairwiseDisjoint
    {n : ℕ} (τ : Fin (n + 1) → NNReal) (hτ : Monotone τ)
    (I : Finset (Fin n)) (k : I → ℕ)
    (Bs : ∀ i : I, Fin (k i) → MeasurableSetNNReal)
    (hBs :
      ∀ i,
        Pairwise (fun u v ↦ Disjoint (((Bs i u).1 : Set NNReal)) (((Bs i v).1 : Set NNReal)))) :
    Pairwise
      (fun p q : (i : I) × Fin (k i) ↦
        Disjoint
          ((((Bs p.1 p.2).1 : Set NNReal) ×ˢ Set.Ioc (τ p.1.1.castSucc) (τ p.1.1.succ)))
          ((((Bs q.1 q.2).1 : Set NNReal) ×ˢ Set.Ioc (τ q.1.1.castSucc) (τ q.1.1.succ)))) := by
  intro p q hpq
  rcases p with ⟨i, u⟩
  rcases q with ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    have huv : u ≠ v := by
      intro huv
      apply hpq
      cases huv
      rfl
    -- inside one strip, the flattened pattern cells are already pairwise disjoint
    -- in the spatial coordinate, so the product rectangles are disjoint as well.
    refine Set.disjoint_left.2 ?_
    intro z hz₁ hz₂
    exact Set.disjoint_left.mp (hBs i huv) hz₁.1 hz₂.1
  · have hij_val : i.1 ≠ j.1 := by
      intro hij_val
      exact hij (Subtype.ext hij_val)
    rcases lt_or_gt_of_ne hij_val with hij_lt | hij_gt
    · -- distinct block indices correspond to disjoint adjacent time strips on the
      -- monotone grid, so no point can lie in both product rectangles.
      refine Set.disjoint_left.2 ?_
      intro z hz₁ hz₂
      have hle : τ i.1.succ ≤ τ j.1.castSucc := by
        exact hτ (show i.1.succ ≤ j.1.castSucc by
          exact Fin.succ_le_castSucc_iff.mpr (Nat.succ_le_of_lt hij_lt))
      exact (Set.Ioc_disjoint_Ioc_of_le hle).le_bot ⟨hz₁.2, hz₂.2⟩
    · -- the reverse inequality gives the symmetric disjointness statement.
      refine Set.disjoint_left.2 ?_
      intro z hz₁ hz₂
      have hle : τ j.1.succ ≤ τ i.1.castSucc := by
        exact hτ (show j.1.succ ≤ i.1.castSucc by
          exact Fin.succ_le_castSucc_iff.mpr (Nat.succ_le_of_lt hij_gt))
      exact (Set.Ioc_disjoint_Ioc_of_le hle).le_bot ⟨hz₂.2, hz₁.2⟩

/-- Finite blocks of measurable-set evaluations on adjacent time strips are independent. -/
private theorem stripFirstCoordinate_evalBlock_iIndepFun_of_monotoneTimes
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {n : ℕ} (τ : Fin (n + 1) → NNReal) (hτ : Monotone τ)
    (I : Finset (Fin n)) (J : (i : I) → Finset MeasurableSetNNReal) :
    iIndepFun
      (fun i ω (j : J i) ↦
        stripFirstCoordinate X (τ i.1.castSucc) (τ i.1.succ) ω j.1.1)
      (P : Measure Ω) :=
by
  classical
  let e : (i : I) → Fin (Fintype.card (J i)) ≃ J i := fun i ↦ (Fintype.equivFin (J i)).symm
  let As : (i : I) → Fin (Fintype.card (J i)) → MeasurableSetNNReal := fun i j ↦ (e i j).1
  choose k Bs hBs collapse hcollapse_meas hcollapse_spec using
    fun i ↦ measurableSetTupleFactorsThroughPatternCells (As i)
  let rect : (p : (i : I) × Fin (k i)) → Set (NNReal × NNReal) := fun p ↦
    (((Bs p.1 p.2).1 : Set NNReal) ×ˢ Set.Ioc (τ p.1.1.castSucc) (τ p.1.1.succ))
  have hrect_meas : ∀ p, MeasurableSet (rect p) := by
    intro p
    exact (Bs p.1 p.2).2.prod measurableSet_Ioc
  have hrect_disj :
      Pairwise (fun p q : (i : I) × Fin (k i) ↦ Disjoint (rect p) (rect q)) :=
    stripPatternRectangles_pairwiseDisjoint τ hτ I k Bs hBs
  let Y : (p : (i : I) × Fin (k i)) → Ω → ENNReal := fun p ω ↦ X ω (rect p)
  have hY_meas : ∀ p, Measurable (Y p) := by
    intro p
    -- each flattened rectangle count is an ordinary measurable evaluation of the
    -- source random measure.
    exact ((Measure.measurable_coe (hrect_meas p)).comp hX.1.measurable)
  have hFlat : iIndepFun Y (P : Measure Ω) := by
    -- all flattened rectangles are pairwise disjoint, so the source PPP gives the
    -- full flat Sigma-indexed independence in one application.
    exact
      poissonPointProcess_iIndepFun_of_finite_pairwiseDisjoint
        P ν X hX rect hrect_meas hrect_disj
  have hGrouped :
      iIndepFun (fun i ω ↦ fun u : Fin (k i) ↦ Y ⟨i, u⟩ ω) (P : Measure Ω) := by
    -- regroup the flat Sigma-indexed family back into one finite block for each
    -- time strip.
    exact groupedCellCount_iIndepFun_of_flattened P Y hY_meas hFlat
  let recover : (i : I) → (Fin (k i) → ENNReal) → J i → ENNReal := fun i y j ↦
    collapse i y ((e i).symm j)
  have hrecover_meas : ∀ i, Measurable (recover i) := by
    intro i
    -- recovering one original block is just the measurable collapse map followed
    -- by coordinate reindexing along the chosen finite equivalence.
    refine Measurable.of_eval fun j ↦ ?_
    exact (measurable_pi_apply ((e i).symm j)).comp (hcollapse_meas i)
  have hRecovered :
      iIndepFun
        (fun i ω ↦ recover i (fun u : Fin (k i) ↦ Y ⟨i, u⟩ ω))
        (P : Measure Ω) := by
    -- measurably collapsing each disjoint cell block preserves independence across
    -- the outer strip index.
    exact hGrouped.comp recover hrecover_meas
  -- the collapse identities turn the recovered cell-count blocks back into the
  -- original strip-evaluation blocks.
  refine hRecovered.congr ?_
  intro i
  exact Filter.Eventually.of_forall fun ω ↦ by
    ext j
    let μi : Measure NNReal := stripFirstCoordinate X (τ i.1.castSucc) (τ i.1.succ) ω
    have hcoord :
        collapse i (fun u : Fin (k i) ↦ μi ((Bs i u).1)) ((e i).symm j) =
          μi j.1.1 := by
      simpa [As, μi] using
        (congrArg (fun g ↦ g ((e i).symm j)) (hcollapse_spec i μi)).symm
    have hrect_eval :
        (fun u : Fin (k i) ↦ Y ⟨i, u⟩ ω) =
          fun u : Fin (k i) ↦ μi ((Bs i u).1) := by
      funext u
      simpa [Y, rect, μi] using
        (stripFirstCoordinate_apply
          X (τ i.1.castSucc) (τ i.1.succ) ω (Bs i u).2).symm
    simpa [recover, hrect_eval] using hcoord

/-- Finite block independence on cylinder generators upgrades to
independence of the full function-valued family. -/
private theorem iIndepFun_of_finiteBlockCylinders
    {I : Type*} [Fintype I] {κ : I → Type*} {β : I → Type*}
    [∀ i, MeasurableSpace (β i)]
    (P : ProbabilityMeasure Ω)
    (F : (i : I) → Ω → κ i → β i)
    (hF : ∀ i, Measurable (fun ω j ↦ F i ω j))
    (hBlock :
      ∀ J : (i : I) → Finset (κ i),
        iIndepFun (fun i ω (j : J i) ↦ F i ω j.1) (P : Measure Ω)) :
    iIndepFun (fun i ω ↦ F i ω) (P : Measure Ω) := by
  classical
  refine
    iIndepFun_of_iIndepSets_preimage_generators (μ := (P : Measure Ω))
      (X := fun i ω ↦ F i ω) (hX := hF)
      (ℰ := fun i ↦ measurableCylinders (fun _ : κ i ↦ β i)) ?_ ?_ ?_
  · intro i
    simpa using
      (MeasureTheory.isPiSystem_measurableCylinders :
        IsPiSystem (measurableCylinders (fun _ : κ i ↦ β i)))
  · intro i
    simpa using
      (MeasureTheory.generateFrom_measurableCylinders :
        MeasurableSpace.generateFrom (measurableCylinders (fun _ : κ i ↦ β i)) =
          MeasurableSpace.pi)
  · rw [ProbabilityTheory.iIndepSets_iff]
    intro S sets hsets
    have hCyl :
        ∀ i, ∃ J : Finset (κ i), ∃ T : Set ((j : J) → β i),
          MeasurableSet T ∧
            (i ∈ S → sets i = (fun ω ↦ F i ω) ⁻¹' cylinder J T) := by
      intro i
      by_cases hi : i ∈ S
      · rcases hsets i hi with ⟨C, hC, hCeq⟩
        rcases (MeasureTheory.mem_measurableCylinders C).1 hC with ⟨J, T, hT, rfl⟩
        exact ⟨J, T, hT, fun _ ↦ hCeq.symm⟩
      · exact ⟨∅, Set.univ, MeasurableSet.univ, fun h ↦ False.elim (hi h)⟩
    choose J T hT hEq using hCyl
    have hBlockJ :
        iIndepFun (fun i ω (j : J i) ↦ F i ω j.1) (P : Measure Ω) :=
      hBlock J
    have hMul :
        (P : Measure Ω) (⋂ i ∈ S, (fun ω : Ω ↦ fun j : J i ↦ F i ω j.1) ⁻¹' T i) =
          ∏ i ∈ S, (P : Measure Ω) ((fun ω : Ω ↦ fun j : J i ↦ F i ω j.1) ⁻¹' T i) := by
      -- the chosen cylinder at each index depends on only finitely many inner
      -- coordinates, so the corresponding block family is covered by the finite-block owner.
      exact hBlockJ.measure_inter_preimage_eq_mul S (fun i hi ↦ hT i)
    have hrewrite :
        ∀ i, i ∈ S →
          (fun ω : Ω ↦ fun j : J i ↦ F i ω j.1) ⁻¹' T i = sets i := by
      intro i hi
      calc
        (fun ω : Ω ↦ fun j : J i ↦ F i ω j.1) ⁻¹' T i
            = (fun ω ↦ F i ω) ⁻¹' cylinder (J i) (T i) := by
                ext ω
                rfl
        _ = sets i := by
              simpa using (hEq i hi).symm
    have hInter :
        (⋂ i ∈ S, sets i) =
          ⋂ i ∈ S, (fun ω : Ω ↦ fun j : J i ↦ F i ω j.1) ⁻¹' T i := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h i hi
        have hω : ω ∈ sets i := h i hi
        rwa [← hrewrite i hi] at hω
      · intro h i hi
        have hω :
            ω ∈ (fun ω : Ω ↦ fun j : J i ↦ F i ω j.1) ⁻¹' T i := h i hi
        rwa [hrewrite i hi] at hω
    have hProd :
        ∏ i ∈ S, (P : Measure Ω) ((fun ω : Ω ↦ fun j : J i ↦ F i ω j.1) ⁻¹' T i) =
          ∏ i ∈ S, (P : Measure Ω) (sets i) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      rw [hrewrite i hi]
    -- replacing each generator event by its finite-coordinate block form turns the
    -- cylinder product formula into the desired independence identity.
    calc
      (P : Measure Ω) (⋂ i ∈ S, sets i)
          = (P : Measure Ω) (⋂ i ∈ S, (fun ω : Ω ↦ fun j : J i ↦ F i ω j.1) ⁻¹' T i) := by
              rw [hInter]
      _ = ∏ i ∈ S, (P : Measure Ω) ((fun ω : Ω ↦ fun j : J i ↦ F i ω j.1) ⁻¹' T i) := hMul
      _ = ∏ i ∈ S, (P : Measure Ω) (sets i) := hProd

/-- The full measurable-set evaluation families on a finite grid of adjacent time strips are independent. -/
private theorem stripFirstCoordinate_evalFamily_iIndepFunFin_of_monotoneTimes
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {n : ℕ} (τ : Fin (n + 1) → NNReal) (hτ : Monotone τ) :
    iIndepFun
      (fun (i : Fin n) ω (A : MeasurableSetNNReal) ↦
        stripFirstCoordinate X (τ i.castSucc) (τ i.succ) ω A.1)
      (P : Measure Ω) :=
by
  classical
  let F : (i : Fin n) → Ω → MeasurableSetNNReal → ENNReal := fun i ω A ↦
    stripFirstCoordinate X (τ i.castSucc) (τ i.succ) ω A.1
  have hF : ∀ i : Fin n, Measurable (fun ω A ↦ F i ω A) := by
    intro i
    -- each evaluation family is coordinatewise measurable because it is ordinary
    -- measurable-set evaluation composed with the strip random measure.
    refine Measurable.of_eval fun A ↦ ?_
    exact
      ((Measure.measurable_coe A.2).comp
        (stripFirstCoordinate_measurable X hX.1.measurable (τ i.castSucc) (τ i.succ)))
  have hBlock :
      ∀ J : (i : Fin n) → Finset MeasurableSetNNReal,
        iIndepFun (fun i ω (j : J i) ↦ F i ω j.1) (P : Measure Ω) := by
    intro J
    let Juniv : (i : (Finset.univ : Finset (Fin n))) → Finset MeasurableSetNNReal := fun i ↦
      J i.1
    have hUniv :
        iIndepFun (fun i ω (j : Juniv i) ↦ F i.1 ω j.1) (P : Measure Ω) := by
      -- the previously closed block owner already gives independence on the
      -- `univ`-indexed subtype carrying all strip coordinates.
      simpa [Juniv, F] using
        stripFirstCoordinate_evalBlock_iIndepFun_of_monotoneTimes
          P ν X hX τ hτ (Finset.univ : Finset (Fin n)) Juniv
    have hsurj :
        Function.Surjective (fun i : ↥(Finset.univ : Finset (Fin n)) ↦ i.1) := by
      intro i
      exact ⟨⟨i, by simp⟩, rfl⟩
    -- forgetting the trivial `i ∈ univ` proof reindexes the same block family back
    -- to the original `Fin n` coordinates.
    exact hUniv.of_precomp hsurj
  -- measurable cylinders generate the function-space sigma-algebra, so finite block
  -- independence upgrades directly to independence of the full evaluation families.
  simpa [F] using iIndepFun_of_finiteBlockCylinders P F hF hBlock

/-- Finite prefixes of the strip random measures themselves are
independent. -/
private theorem stripFirstCoordinate_iIndepFunFin_of_monotoneTimes
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    {n : ℕ} (τ : Fin (n + 1) → NNReal) (hτ : Monotone τ) :
    iIndepFun
      (fun (i : Fin n) ω ↦ stripFirstCoordinate X (τ i.castSucc) (τ i.succ) ω)
      (P : Measure Ω) := by
  let stripFamily : Ω → Fin n → Measure NNReal := fun ω i ↦
    stripFirstCoordinate X (τ i.castSucc) (τ i.succ) ω
  have hstripFamily_meas : Measurable stripFamily := by
    -- each coordinate of the strip tuple is a measurable random measure.
    refine Measurable.of_eval fun i ↦ ?_
    exact stripFirstCoordinate_measurable X hX.1.measurable (τ i.castSucc) (τ i.succ)
  have hMeas :
      ∀ i : Fin n, AEMeasurable (fun ω ↦ stripFamily ω i) (P : Measure Ω) := by
    intro i
    exact (stripFirstCoordinate_measurable X hX.1.measurable (τ i.castSucc) (τ i.succ)).aemeasurable
  have hEvalMeas :
      ∀ i : Fin n,
        AEMeasurable
          (fun ω ↦ measureMeasurableSetEvaluationFamily (stripFamily ω i))
          (P : Measure Ω) := by
    intro i
    exact
      (measurable_measureMeasurableSetEvaluationFamily.comp
        (stripFirstCoordinate_measurable X hX.1.measurable (τ i.castSucc) (τ i.succ))).aemeasurable
  have hEvalMap :
      (P : Measure Ω).map
          (fun ω i ↦ measureMeasurableSetEvaluationFamily (stripFamily ω i)) =
        Measure.pi
          (fun i : Fin n ↦
            (P : Measure Ω).map
              (fun ω ↦ measureMeasurableSetEvaluationFamily (stripFamily ω i))) := by
    -- the remaining function-valued evaluation owner packages exactly the
    -- coordinate family that generates the Giry sigma-algebra on `Measure NNReal`.
    exact (iIndepFun_iff_map_fun_eq_pi_map hEvalMeas).1
      (stripFirstCoordinate_evalFamily_iIndepFunFin_of_monotoneTimes P ν X hX τ hτ)
  let evalTuple :
      (Fin n → Measure NNReal) → Fin n → MeasurableSetNNReal → ENNReal := fun ξ i ↦
    measureMeasurableSetEvaluationFamily (ξ i)
  have hevalTuple_meas : Measurable evalTuple := by
    -- tuple evaluation is coordinatewise measurable because each coordinate is the
    -- usual measurable-set evaluation map on `Measure NNReal`.
    refine Measurable.of_eval fun i ↦ ?_
    exact measurable_measureMeasurableSetEvaluationFamily.comp (measurable_pi_apply i)
  let jointLaw : ProbabilityMeasure (Fin n → Measure NNReal) :=
    ⟨(P : Measure Ω).map (fun ω i ↦ stripFamily ω i),
      Measure.isProbabilityMeasure_map hstripFamily_meas.aemeasurable⟩
  -- Local instance justification (proof-local temporary data): the product law and its mapped marginals require probability and sigma-finiteness instances for these pushforwards.
  letI : ∀ i : Fin n,
      IsProbabilityMeasure ((P : Measure Ω).map (fun ω ↦ stripFamily ω i)) := fun i ↦
    Measure.isProbabilityMeasure_map (hMeas i)
  let productLaw : ProbabilityMeasure (Fin n → Measure NNReal) :=
    ⟨Measure.pi (fun i : Fin n ↦ (P : Measure Ω).map (fun ω ↦ stripFamily ω i)), inferInstance⟩
  have hMarginalEvalMap (i : Fin n) :
      (P : Measure Ω).map (fun ω ↦ measureMeasurableSetEvaluationFamily (stripFamily ω i)) =
        ((P : Measure Ω).map (fun ω ↦ stripFamily ω i)).map
          measureMeasurableSetEvaluationFamily := by
    -- each one-time evaluation family is the measurable postcomposition of the
    -- corresponding strip random measure.
    symm
    exact
      (Measure.map_map
        (μ := (P : Measure Ω))
        (f := fun ω ↦ stripFamily ω i)
        (g := measureMeasurableSetEvaluationFamily)
        measurable_measureMeasurableSetEvaluationFamily
        (stripFirstCoordinate_measurable X hX.1.measurable (τ i.castSucc) (τ i.succ)))
  have hJointEval :
      (jointLaw : Measure (Fin n → Measure NNReal)).map evalTuple =
        (productLaw : Measure (Fin n → Measure NNReal)).map evalTuple := by
    calc
      (jointLaw : Measure (Fin n → Measure NNReal)).map evalTuple
          = (P : Measure Ω).map
              (fun ω i ↦ measureMeasurableSetEvaluationFamily (stripFamily ω i)) := by
                exact
                  (Measure.map_map
                    (μ := (P : Measure Ω))
                    (f := fun ω i ↦ stripFamily ω i)
                    (g := evalTuple)
                    hevalTuple_meas
                    hstripFamily_meas)
      _ = Measure.pi
            (fun i : Fin n ↦
              (P : Measure Ω).map
                (fun ω ↦ measureMeasurableSetEvaluationFamily (stripFamily ω i))) := hEvalMap
      _ = Measure.pi
            (fun i : Fin n ↦
              ((P : Measure Ω).map (fun ω ↦ stripFamily ω i)).map
                measureMeasurableSetEvaluationFamily) := by
                  congr 1
                  funext i
                  exact hMarginalEvalMap i
      _ = (productLaw : Measure (Fin n → Measure NNReal)).map evalTuple := by
            symm
            simpa [productLaw, evalTuple] using
              (Measure.pi_map_pi
                (μ := fun i : Fin n ↦ (P : Measure Ω).map (fun ω ↦ stripFamily ω i))
                (f := fun _ : Fin n ↦ measureMeasurableSetEvaluationFamily)
                (fun _ : Fin n ↦ measurable_measureMeasurableSetEvaluationFamily.aemeasurable))
  have hLawEq : jointLaw = productLaw := by
    -- the full tuple law on `Fin n → Measure NNReal` is determined by the full
    -- evaluation family because that family generates the ambient measurable space.
    exact
      probabilityMeasureEqOfMapEqOfComapPi
        (Ω' := Fin n → Measure NNReal)
        (ι := Fin n)
        (α := fun _ : Fin n ↦ MeasurableSetNNReal → ENNReal)
        (P := jointLaw)
        (Q := productLaw)
        (X := evalTuple)
        measurePiMeasurableSpace_eq_comap_measureMeasurableSetEvaluationFamily
        hJointEval
  have hMapEq :
      (P : Measure Ω).map (fun ω i ↦ stripFamily ω i) =
        Measure.pi (fun i : Fin n ↦ (P : Measure Ω).map (fun ω ↦ stripFamily ω i)) := by
    simpa [jointLaw, productLaw] using congrArg
      (fun Q : ProbabilityMeasure (Fin n → Measure NNReal) ↦ (Q : Measure (Fin n → Measure NNReal)))
      hLawEq
  -- the tuple law identified above is exactly the finite-index `iIndepFun`
  -- criterion for the strip random measures.
  exact (iIndepFun_iff_map_fun_eq_pi_map hMeas).2 <| by
    simpa [stripFamily] using hMapEq

/-- The strip random measures on a monotone natural-time grid form an
independent family. -/
theorem stripFirstCoordinate_iIndepFun_of_monotoneTimes
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    (τ : ℕ → NNReal) (hτ : Monotone τ) :
    iIndepFun
      (fun i ω ↦ stripFirstCoordinate X (τ i) (τ (i + 1)) ω)
      (P : Measure Ω) := by
  -- reduce the nat-indexed family to each finite subset, realize that subset as
  -- a restriction of one anchored finite prefix, and invoke the finite-prefix strip owner.
  refine iIndepFun_iff_finset.2 ?_
  intro s
  by_cases hs : s.Nonempty
  · let N : ℕ := s.max' hs + 1
    let times : Fin (N + 1) → NNReal := fun i ↦ τ i
    have htimes : Monotone times := by
      intro i j hij
      exact hτ (show (i : ℕ) ≤ (j : ℕ) by simpa using hij)
    have hprefix :
        iIndepFun
          (fun i : Fin N ↦ fun ω ↦ stripFirstCoordinate X (times i.castSucc) (times i.succ) ω)
          (P : Measure Ω) := by
      -- this is exactly the finite-prefix theorem specialized to the natural-time
      -- grid restricted to the first `N + 1` endpoints.
      exact stripFirstCoordinate_iIndepFunFin_of_monotoneTimes P ν X hX times htimes
    let g : s → Fin N := fun x ↦
      ⟨x.1, Nat.lt_of_le_of_lt (s.le_max' x.1 x.2) (Nat.lt_succ_self _)⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      exact Fin.ext_iff.mp hab
    -- every requested finite set of strips is obtained by restricting the prefix
    -- family to the corresponding indices.
    exact hprefix.precomp (g := g) hg
  · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst hs'
    -- the empty family is independent for trivial reasons.
    simpa using
      (iIndepFun.of_subsingleton
        (μ := (P : Measure Ω))
        (X := fun i ω ↦ stripFirstCoordinate X (τ i) (τ (i + 1)) ω))

/-- The nonnegative-real integrals of adjacent strips of a Poisson point process form an
independent family along a monotone time grid. -/
theorem stripPoissonIntegral_toNNReal_iIndepFun_of_monotoneTimes
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess (ν.prod MeasureTheory.nnrealLebesgue) P X)
    (τ : ℕ → NNReal) (hτ : Monotone τ) :
    iIndepFun
      (fun i ω ↦
        ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X (τ i) (τ (i + 1)) ω).toNNReal))
      (P : Measure Ω) := by
  let stripMeasure : ℕ → Ω → Measure NNReal := fun i ω ↦
    stripFirstCoordinate X (τ i) (τ (i + 1)) ω
  let integrateStrip : Measure NNReal → NNReal := fun ξ ↦
    (∫⁻ x, (x : ENNReal) ∂ ξ).toNNReal
  have hintegrateStrip : Measurable integrateStrip := by
    -- the strip integral is measurable on `Measure NNReal`, and `toNNReal`
    -- preserves measurability.
    exact ENNReal.measurable_toNNReal.comp
      (Measure.measurable_lintegral measurable_coe_nnreal_ennreal)
  have hstrip :
      iIndepFun stripMeasure (P : Measure Ω) :=
    stripFirstCoordinate_iIndepFun_of_monotoneTimes P ν X hX τ hτ
  -- once the strip random measures are independent, the strip integrals are just a
  -- measurable postcomposition by `integrateStrip`.
  exact hstrip.comp (fun _ ↦ integrateStrip) (fun _ ↦ hintegrateStrip)

end ProbabilityTheory
