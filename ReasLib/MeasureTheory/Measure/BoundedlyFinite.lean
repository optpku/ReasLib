module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

universe u

variable {E : Type u}

/-- The space of boundedly finite measures on `E` consists of the measures that assign finite
mass to every bounded measurable subset of `E`. -/
def BoundedlyFiniteMeasure (E : Type u) [PseudoMetricSpace E] [MeasurableSpace E] : Type u :=
  {μ : Measure E // ∀ ⦃A : Set E⦄, MeasurableSet A → Bornology.IsBounded A → μ A < ∞}

namespace BoundedlyFiniteMeasure

variable [PseudoMetricSpace E] [MeasurableSpace E]

/-- A boundedly finite measure can be interpreted as an ordinary measure. -/
@[coe] def toMeasure : BoundedlyFiniteMeasure E → Measure E := Subtype.val

/-- A boundedly finite measure coerces to its underlying measure. -/
instance instCoe : Coe (BoundedlyFiniteMeasure E) (Measure E) := ⟨toMeasure⟩

/-- A boundedly finite measure assigns finite mass to every bounded measurable subset of `E`. -/
theorem lt_top_of_isBounded (μ : BoundedlyFiniteMeasure E) {A : Set E}
    (hA : MeasurableSet A) (hA_bdd : Bornology.IsBounded A) :
    (μ : Measure E) A < ∞ :=
  μ.2 hA hA_bdd

end BoundedlyFiniteMeasure

/-- The random-measure sigma-algebra is the smallest sigma-algebra on boundedly finite measures
for which each evaluation `μ ↦ μ(A)` on a bounded measurable set `A` is measurable. -/
abbrev randomMeasureMeasurableSpace (E : Type u) [PseudoMetricSpace E]
    [MeasurableSpace E] :
    MeasurableSpace (BoundedlyFiniteMeasure E) :=
  ⨆ (A : Set E) (_ : MeasurableSet A) (_ : Bornology.IsBounded A),
    (borel ℝ≥0∞).comap fun μ ↦ (μ : Measure E) A

/-- The random-measure sigma-algebra is the supremum of the comaps of the Borel sigma-algebra on
the extended nonnegative reals along evaluations on bounded measurable sets. -/
@[simp]
theorem randomMeasureMeasurableSpace_def [PseudoMetricSpace E] [MeasurableSpace E] :
    randomMeasureMeasurableSpace E =
      ⨆ (A : Set E) (_ : MeasurableSet A) (_ : Bornology.IsBounded A),
        (borel ℝ≥0∞).comap fun μ : BoundedlyFiniteMeasure E ↦ (μ : Measure E) A :=
  rfl

/-- The ambient measurable structure on boundedly finite measures is the sigma-algebra generated
by evaluations on bounded measurable sets. -/
instance BoundedlyFiniteMeasure.instMeasurableSpace [PseudoMetricSpace E] [MeasurableSpace E] :
    MeasurableSpace (BoundedlyFiniteMeasure E) :=
  randomMeasureMeasurableSpace E

/-- Evaluation on a bounded measurable set is measurable for the random-measure sigma-algebra. -/
theorem measurable_apply_of_isBounded [PseudoMetricSpace E] [MeasurableSpace E]
    (A : Set E) (hA : MeasurableSet A)
    (hA_bdd : Bornology.IsBounded A) :
    Measurable fun μ : BoundedlyFiniteMeasure E ↦ (μ : Measure E) A := by
  exact Measurable.of_comap_le <|
    le_iSup_of_le A <| le_iSup_of_le hA <| le_iSup_of_le hA_bdd <| le_rfl

namespace MeasureTheory.ProbabilityMeasure

variable [PseudoMetricSpace E] [MeasurableSpace E]

/-- The canonical inclusion of probability measures into the space of boundedly finite measures. -/
def toBoundedlyFiniteMeasure (μ : ProbabilityMeasure E) : BoundedlyFiniteMeasure E :=
  ⟨μ, fun A _ _ ↦ measure_lt_top (μ : Measure E) A⟩

/-- Coercing the inclusion of a probability measure to an ordinary measure recovers its original
underlying measure. -/
@[simp] theorem toMeasure_toBoundedlyFiniteMeasure (μ : ProbabilityMeasure E) :
    (μ.toBoundedlyFiniteMeasure : Measure E) = (μ : Measure E) :=
  rfl

open Metric

variable [hBorel : BorelSpace E]

include hBorel

/-- Evaluations on arbitrary measurable sets are measurable for the
restriction of `randomMeasureMeasurableSpace E` to `ProbabilityMeasure E`. -/
theorem measurable_apply_comap_toBoundedlyFiniteMeasure {A : Set E} (hA : MeasurableSet A) :
    @Measurable (ProbabilityMeasure E) ℝ≥0∞
      (MeasurableSpace.comap ProbabilityMeasure.toBoundedlyFiniteMeasure
        (randomMeasureMeasurableSpace E))
      (borel ℝ≥0∞)
      (fun μ ↦ (μ : Measure E) A) := by
  classical
  by_cases hE : Nonempty E
  · let x0 : E := Classical.choice hE
    have hbounded :
        ∀ n : ℕ,
          @Measurable (ProbabilityMeasure E) ℝ≥0∞
            (MeasurableSpace.comap ProbabilityMeasure.toBoundedlyFiniteMeasure
              (randomMeasureMeasurableSpace E))
            (borel ℝ≥0∞)
            (fun μ ↦ (μ : Measure E) (A ∩ Metric.closedBall x0 n)) := by
      intro n
      -- each truncated evaluation is one of the defining bounded generators.
      let C := A ∩ Metric.closedBall x0 n
      have hcomp :=
        (measurable_apply_of_isBounded C (hA.inter measurableSet_closedBall)
          (Metric.isBounded_closedBall.subset inter_subset_right)).comp
          (comap_measurable toBoundedlyFiniteMeasure)
      have hEval :
          ((fun ν : BoundedlyFiniteMeasure E ↦ (ν : Measure E) C) ∘
            toBoundedlyFiniteMeasure) = fun μ : ProbabilityMeasure E ↦ (μ : Measure E) C := by
        funext μ
        exact congrArg (fun ν : Measure E ↦ ν C) (toMeasure_toBoundedlyFiniteMeasure μ)
      rw [hEval] at hcomp
      rw [← BorelSpace.measurable_eq (α := ℝ≥0∞)]
      exact hcomp
    have hmono : Monotone fun n : ℕ ↦ A ∩ Metric.closedBall x0 n := by
      intro m n hmn
      exact
        inter_subset_inter_right A
          (Metric.closedBall_subset_closedBall (Nat.cast_le.2 hmn))
    have hUnion : (⋃ n : ℕ, A ∩ Metric.closedBall x0 n) = A := by
      -- closed balls exhaust the ambient separable pseudometric space.
      simpa using Metric.iUnion_inter_closedBall_nat A x0
    have hMeasSup :
        @Measurable (ProbabilityMeasure E) ℝ≥0∞
          (MeasurableSpace.comap ProbabilityMeasure.toBoundedlyFiniteMeasure
            (randomMeasureMeasurableSpace E))
          (borel ℝ≥0∞)
          (fun μ : ProbabilityMeasure E ↦
            ⨆ n : ℕ, (μ : Measure E) (A ∩ Metric.closedBall x0 n)) :=
      Measurable.iSup hbounded
    have hpoint :
        ∀ μ : ProbabilityMeasure E,
          (μ : Measure E) A = ⨆ n : ℕ, (μ : Measure E) (A ∩ Metric.closedBall x0 n) := by
      intro μ
      -- continuity from below identifies the full evaluation with the supremum of
      -- its bounded truncations.
      have hmuUnion :
          (μ : Measure E) (⋃ n : ℕ, A ∩ Metric.closedBall x0 n) =
            ⨆ n : ℕ, (μ : Measure E) (A ∩ Metric.closedBall x0 n) :=
        hmono.measure_iUnion
      simpa [hUnion] using hmuUnion
    simpa [funext hpoint] using hMeasSup
  · -- There are no probability measures on an empty base.
    exact @measurable_of_empty (ProbabilityMeasure E) ℝ≥0∞
      (MeasurableSpace.comap toBoundedlyFiniteMeasure (randomMeasureMeasurableSpace E))
      (borel ℝ≥0∞) ⟨fun μ ↦ hE μ.nonempty⟩ (fun μ ↦ (μ : Measure E) A)

/-- Restricting `randomMeasureMeasurableSpace E` to
`ProbabilityMeasure E` recovers the canonical Giry measurable space on probability measures. -/
theorem comap_toBoundedlyFiniteMeasure_eq_comap_toMeasure :
    MeasurableSpace.comap ProbabilityMeasure.toBoundedlyFiniteMeasure
      (randomMeasureMeasurableSpace E) =
        MeasurableSpace.comap (fun μ : ProbabilityMeasure E ↦ (μ : Measure E))
          (inferInstance : MeasurableSpace (Measure E)) := by
  refine le_antisymm ?_ ?_
  · -- bounded measurable evaluations are already measurable for the inherited
    -- Giry sigma-algebra, so every generator of `𝕄` survives the restriction.
    rw [randomMeasureMeasurableSpace_def]
    simp_rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun A ↦ iSup_le fun hA ↦ iSup_le fun _ ↦ ?_
    rw [MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq (α := ℝ≥0∞)]
    have hEval :
        ((fun ν : BoundedlyFiniteMeasure E ↦ (ν : Measure E) A) ∘
          toBoundedlyFiniteMeasure) = fun μ : ProbabilityMeasure E ↦ (μ : Measure E) A := by
      funext μ
      exact congrArg (fun ν : Measure E ↦ ν A) (toMeasure_toBoundedlyFiniteMeasure μ)
    rw [hEval]
    exact ((Measure.measurable_coe hA).comp
      (comap_measurable (fun μ : ProbabilityMeasure E ↦ (μ : Measure E)))).comap_le
  · -- arbitrary measurable-set evaluations are measurable by bounded-ball
    -- exhaustion, so the full Giry sigma-algebra is contained in the restriction of `𝕄`.
    exact
      (Measure.measurable_of_measurable_coe
        (fun μ : ProbabilityMeasure E ↦ (μ : Measure E))
        (fun A hA ↦ measurable_apply_comap_toBoundedlyFiniteMeasure (E := E) hA)).comap_le

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.Measure

variable [PseudoMetricSpace E] [MeasurableSpace E]

/-- A locally finite measure restricted to a compact set assigns finite mass to every
measurable set. -/
lemma restrict_apply_lt_top_of_isCompact
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {K A : Set E}
    (hK : IsCompact K) (hA : MeasurableSet A) :
    (μ.restrict K) A < ∞ := by
  -- Proof comment: the restricted mass is bounded by the mass of the compact carrier `K`.
  rw [Measure.restrict_apply hA]
  exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) hK.measure_lt_top

/-- Restricting a locally finite measure to a compact set gives a boundedly finite measure. -/
noncomputable def restrictToBoundedlyFinite
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (K : Set E) (hK : IsCompact K) :
    BoundedlyFiniteMeasure E :=
  ⟨μ.restrict K, fun _ hA _hA_bdd ↦ restrict_apply_lt_top_of_isCompact (μ := μ) (K := K) hK hA⟩

/-- The underlying measure of the boundedly finite compact restriction is the usual restriction. -/
@[simp] theorem toMeasure_restrictToBoundedlyFinite
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (K : Set E) (hK : IsCompact K) :
    (μ.restrictToBoundedlyFinite K hK : Measure E) = μ.restrict K :=
  rfl

end MeasureTheory.Measure
