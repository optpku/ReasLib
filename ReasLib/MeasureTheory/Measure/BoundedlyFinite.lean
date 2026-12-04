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

namespace BoundedlyFiniteMeasure

variable {Omega F : Type*}

/-- A measure finite on all positive integer-radius balls about one center defines a
boundedly finite measure with the same underlying measure. -/
noncomputable def of_centerBallFinite
    [PseudoMetricSpace F] [MeasurableSpace F]
    (x0 : F) (ν : Measure F)
    (hν : ∀ n : ℕ, ν (Metric.ball x0 ((n : ℝ) + 1)) < ∞) :
    BoundedlyFiniteMeasure F := by
  refine ⟨ν, ?_⟩
  intro A hA hA_bdd
  -- Proof comment: every bounded set lies in some large ball around the fixed center `x0`.
  obtain ⟨r, hrA⟩ := hA_bdd.subset_ball x0
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hsubset : A ⊆ Metric.ball x0 ((n : ℝ) + 1) := by
    intro y hy
    have hy_lt : dist y x0 < r := by
      exact hrA hy
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le hy_lt (by linarith)
  exact lt_of_le_of_lt (MeasureTheory.measure_mono hsubset) (hν n)

/-- Coercing a subtype-built boundedly finite measure to a measure preserves each evaluation. -/
@[simp] theorem coe_mk_apply
    [PseudoMetricSpace F] [MeasurableSpace F]
    (ν : Measure F)
    (hν : ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A → ν A < ∞)
    (A : Set F) :
    (((⟨ν, hν⟩ : BoundedlyFiniteMeasure F) : Measure F) A) = ν A :=
  rfl

/-- The zero measure has finite mass on all bounded measurable sets. -/
theorem zero_measure_isBoundedlyFinite
    [PseudoMetricSpace F] [MeasurableSpace F] :
    ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A → (0 : Measure F) A < ∞ := by
  intro A hA hA_bdd
  simp

/-- A measure with non-infinite mass on bounded measurable sets defines a boundedly finite measure
with the same underlying measure. -/
noncomputable def of_finiteOnBounded
    [PseudoMetricSpace F] [MeasurableSpace F]
    (ν : Measure F)
    (hν :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A → ν A ≠ ⊤) :
    BoundedlyFiniteMeasure F :=
  ⟨ν, fun {_A} hA hA_bdd ↦ lt_top_iff_ne_top.mpr (hν hA hA_bdd)⟩

/-- A map into boundedly finite measures is measurable if every bounded measurable-set
evaluation is measurable. -/
theorem measurable_of_measurable_apply
    [MeasurableSpace Omega] [PseudoMetricSpace F] [MeasurableSpace F]
    {Z : Omega → BoundedlyFiniteMeasure F}
    (hZ :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A →
        Measurable fun ω ↦ ((Z ω : BoundedlyFiniteMeasure F) : Measure F) A) :
    Measurable Z := by
  -- Proof comment: the random-measure sigma-algebra on `BoundedlyFiniteMeasure F` is generated by
  -- bounded measurable evaluations, so measurability follows by checking those generators.
  change @Measurable Omega (BoundedlyFiniteMeasure F) _ (randomMeasureMeasurableSpace F) Z
  refine Measurable.of_comap_le ?_
  rw [randomMeasureMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun A ↦ ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hA ↦ ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hA_bdd ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact (hZ hA hA_bdd).comap_le

/-- Represent a measure-valued map by boundedly finite measures on `Good`, where every centered
ball has finite mass, and by zero outside `Good`. -/
noncomputable def representativeOn
    [PseudoMetricSpace F] [MeasurableSpace F]
    (X : Omega → Measure F) {Good : Set Omega} (decGood : DecidablePred Good)
    (x0 : F) (hfinite : ∀ ⦃ω : Omega⦄, ω ∈ Good →
      ∀ n : ℕ, X ω (Metric.ball x0 ((n : ℝ) + 1)) < ∞) :
    Omega → BoundedlyFiniteMeasure F :=
  fun ω ↦ @dite (BoundedlyFiniteMeasure F) (ω ∈ Good) (decGood ω)
    (fun hω ↦ of_centerBallFinite x0 (X ω) (hfinite hω))
    (fun _ ↦ ⟨0, zero_measure_isBoundedlyFinite⟩)

/-- The underlying measure of the representative is the input measure on `Good`. -/
@[simp] theorem coe_representativeOn_of_mem
    [PseudoMetricSpace F] [MeasurableSpace F]
    (X : Omega → Measure F) {Good : Set Omega} (decGood : DecidablePred Good)
    (x0 : F) (hfinite : ∀ ⦃ω : Omega⦄, ω ∈ Good →
      ∀ n : ℕ, X ω (Metric.ball x0 ((n : ℝ) + 1)) < ∞)
    {ω : Omega} (hω : ω ∈ Good) :
    (representativeOn X decGood x0 hfinite ω : Measure F) = X ω := by
  unfold representativeOn
  rw [dif_pos hω]
  rfl

/-- The underlying measure of the representative is zero outside `Good`. -/
@[simp] theorem coe_representativeOn_of_notMem
    [PseudoMetricSpace F] [MeasurableSpace F]
    (X : Omega → Measure F) {Good : Set Omega} (decGood : DecidablePred Good)
    (x0 : F) (hfinite : ∀ ⦃ω : Omega⦄, ω ∈ Good →
      ∀ n : ℕ, X ω (Metric.ball x0 ((n : ℝ) + 1)) < ∞)
    {ω : Omega} (hω : ω ∉ Good) :
    (representativeOn X decGood x0 hfinite ω : Measure F) = 0 := by
  unfold representativeOn
  rw [dif_neg hω]
  rfl

variable [MeasurableSpace Omega]

/-- The boundedly finite representative of a measurable measure-valued map on a measurable
good event is measurable. -/
theorem measurable_representativeOn
    [PseudoMetricSpace F] [MeasurableSpace F]
    {X : Omega → Measure F} (hX : Measurable X) {Good : Set Omega}
    (decGood : DecidablePred Good) (hGood : MeasurableSet Good) (x0 : F)
    (hfinite : ∀ ⦃ω : Omega⦄, ω ∈ Good →
      ∀ n : ℕ, X ω (Metric.ball x0 ((n : ℝ) + 1)) < ∞) :
    Measurable (representativeOn X decGood x0 hfinite) := by
  refine measurable_of_measurable_apply fun A hA _ ↦ ?_
  have hEval :
      (fun ω ↦ (representativeOn X decGood x0 hfinite ω : Measure F) A) =
        Set.indicator Good (fun ω ↦ X ω A) := by
    funext ω
    by_cases hω : ω ∈ Good
    · simp [hω]
    · simp [hω]
  rw [hEval]
  exact ((Measure.measurable_coe hA).comp hX).indicator hGood

/-- Almost-sure finiteness on all positive integer-radius balls around one center gives a
measurable boundedly finite representative equal almost surely as a measure. -/
theorem exists_measurable_representative
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : ProbabilityMeasure Omega} {X : Omega → Measure F}
    (hX : Measurable X) (x0 : F)
    (hXfinite :
      ∀ n : ℕ, ∀ᵐ ω ∂(P : Measure Omega), X ω (Metric.ball x0 ((n : ℝ) + 1)) < ∞) :
    ∃ Xbf : Omega → BoundedlyFiniteMeasure F,
      Measurable Xbf ∧
      (fun ω ↦ ((Xbf ω : BoundedlyFiniteMeasure F) : Measure F)) =ᵐ[(P : Measure Omega)] X := by
  classical
  let Good : Set Omega := ⋂ n : ℕ, {ω | X ω (Metric.ball x0 ((n : ℝ) + 1)) < ∞}
  have hGoodMeas : MeasurableSet Good := by
    -- Proof comment: `Good` is the intersection of the measurable centered-ball finiteness
    -- events.
    refine MeasurableSet.iInter fun n ↦ ?_
    exact measurableSet_lt
      (((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp hX)) measurable_const
  have hGoodAE : ∀ᵐ ω ∂(P : Measure Omega), ω ∈ Good := by
    -- Proof comment: `ae_all_iff` packages the almost-sure ball finiteness assumptions into one
    -- full-measure event.
    simpa [Good] using (ae_all_iff.2 hXfinite)
  have hfinite : ∀ ⦃ω : Omega⦄, ω ∈ Good →
      ∀ n : ℕ, X ω (Metric.ball x0 ((n : ℝ) + 1)) < ∞ := by
    intro ω hω
    simpa [Good] using hω
  refine ⟨representativeOn X (Classical.decPred Good) x0 hfinite,
    measurable_representativeOn hX (Classical.decPred Good) hGoodMeas x0 hfinite, ?_⟩
  filter_upwards [hGoodAE] with ω hω
  exact coe_representativeOn_of_mem X (Classical.decPred Good) x0 hfinite hω

/-- Coercion of a measurable boundedly finite representative to ordinary measures transports
its law to the law of the original almost-surely equal measure-valued map. -/
theorem map_representative_law
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : ProbabilityMeasure Omega} {X : Omega → Measure F}
    (hX : Measurable X) {Xbf : Omega → BoundedlyFiniteMeasure F}
    (hXbf : Measurable Xbf)
    (hcoe :
      (fun ω ↦ ((Xbf ω : BoundedlyFiniteMeasure F) : Measure F)) =ᵐ[(P : Measure Omega)] X) :
    Measure.map (fun ν : BoundedlyFiniteMeasure F ↦ (ν : Measure F))
        (P.map hXbf.aemeasurable : Measure (BoundedlyFiniteMeasure F)) =
      (P.map hX.aemeasurable : Measure (Measure F)) := by
  have hmeasCoe : Measurable fun ν : BoundedlyFiniteMeasure F ↦ (ν : Measure F) := by
    refine Measure.measurable_of_measurable_coe _ ?_
    intro A hA
    classical
    rcases isEmpty_or_nonempty F with hF | hF
    · have hzero : (fun ν : BoundedlyFiniteMeasure F ↦ (ν : Measure F) A) =
          fun _ ↦ (0 : ℝ≥0∞) := by
        funext ν
        exact @Measure.apply_eq_zero_of_isEmpty F hF _ (ν : Measure F) A
      rw [hzero]
      exact measurable_const
    · obtain ⟨x⟩ := hF
      have hmono : Monotone (fun n : ℕ ↦ A ∩ Metric.closedBall x n) :=
        fun _ _ hmn ↦ Set.inter_subset_inter_right A
          (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
      have hEval (ν : BoundedlyFiniteMeasure F) :
          (ν : Measure F) A = ⨆ n : ℕ, (ν : Measure F) (A ∩ Metric.closedBall x n) := by
        rw [← hmono.measure_iUnion, Metric.iUnion_inter_closedBall_nat]
      simp only [show (fun ν : BoundedlyFiniteMeasure F ↦ (ν : Measure F) A) =
          (fun ν : BoundedlyFiniteMeasure F ↦ ⨆ n : ℕ,
            (ν : Measure F) (A ∩ Metric.closedBall x n)) from funext hEval]
      exact Measurable.iSup fun n ↦ measurable_apply_of_isBounded _
        (hA.inter measurableSet_closedBall) (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  -- Proof comment: collapse the two successive pushforwards and then use the almost-sure coercion
  -- equality of the representative.
  rw [ProbabilityMeasure.toMeasure_map]
  rw [AEMeasurable.map_map_of_aemeasurable hmeasCoe.aemeasurable hXbf.aemeasurable]
  exact MeasureTheory.Measure.map_congr hcoe

end BoundedlyFiniteMeasure
