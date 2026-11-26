module

public import ReasLib.MeasureTheory.Measure.BoundedlyFinite
public import ReasLib.MeasureTheory.Measure.LevyProkhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.GiryMonad

public section

open Set Filter Metric
open scoped ENNReal NNReal Topology

namespace MeasureTheory.ProbabilityMeasure

universe u

variable {E : Type u} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.SeparableSpace E]

/-- Evaluation on a closed set is weak-Borel measurable on
`ProbabilityMeasure E`. -/
private theorem measurable_borel_apply_of_isClosed {F : Set E} (hF : IsClosed F) :
    @Measurable (ProbabilityMeasure E) ℝ≥0∞
      (borel (ProbabilityMeasure E)) (borel ℝ≥0∞)
      (fun μ ↦ (μ : Measure E) F) := by
  -- the Portmanteau closed-set inequality identifies the evaluation map as upper
  -- semicontinuous for the weak topology, hence Borel measurable.
  have husc : UpperSemicontinuous fun μ : ProbabilityMeasure E ↦ (μ : Measure E) F := by
    rw [upperSemicontinuous_iff]
    intro μ
    rw [upperSemicontinuousAt_iff_limsup_le]
    simpa using
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        (L := 𝓝 μ) (μs := fun ν : ProbabilityMeasure E ↦ ν)
        (μ := μ)
        tendsto_id
        (F := F)
        hF)
  -- Local instance justification (defeq pin): semicontinuous measurability uses the explicit weak Borel domain.
  letI : MeasurableSpace (ProbabilityMeasure E) := borel (ProbabilityMeasure E)
  -- Local instance justification (defeq pin): open sets are measurable in this explicit Borel domain.
  letI : OpensMeasurableSpace (ProbabilityMeasure E) := ⟨le_rfl⟩
  exact husc.measurable

/-- Every measurable-set evaluation is weak-Borel measurable on
`ProbabilityMeasure E`. -/
theorem measurable_borel_apply {A : Set E} (hA : MeasurableSet A) :
    @Measurable (ProbabilityMeasure E) ℝ≥0∞
      (borel (ProbabilityMeasure E)) (borel ℝ≥0∞)
      (fun μ ↦ (μ : Measure E) A) := by
  -- closed sets generate the Borel sigma-algebra on `E`, so the measurable
  -- measure-valued map follows from the closed-set evaluation lemma.
  have hcoe :
      @Measurable (ProbabilityMeasure E) (Measure E)
        (borel (ProbabilityMeasure E))
        (inferInstance : MeasurableSpace (Measure E))
        (fun μ : ProbabilityMeasure E ↦ (μ : Measure E)) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure ?_ isPiSystem_isClosed ?_
    · exact BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
    · intro s hs
      exact measurable_borel_apply_of_isClosed (E := E) hs
  exact (Measure.measurable_coe hA).comp hcoe

/-- Weak-dual coordinates are measurable for the inherited Giry
sigma-algebra on `ProbabilityMeasure E`. -/
private theorem measurable_comap_toMeasure_weakDual_apply
    (f : BoundedContinuousFunction E ℝ≥0) :
    @Measurable (ProbabilityMeasure E) ℝ≥0
      (MeasurableSpace.comap (fun μ : ProbabilityMeasure E ↦ (μ : Measure E))
        (inferInstance : MeasurableSpace (Measure E)))
      inferInstance
      (fun μ ↦ μ.toWeakDualBCNN f) := by
  -- each weak-dual coordinate is the `toNNReal` of a measurable `lintegral`.
  simp_rw [ProbabilityMeasure.toWeakDualBCNN_apply]
  exact
    ENNReal.measurable_toNNReal.comp
      ((Measure.measurable_lintegral
        (measurable_coe_nnreal_ennreal.comp f.continuous.measurable)).comp
        (comap_measurable (fun μ : ProbabilityMeasure E ↦ (μ : Measure E))))

/-- The weak topology on `ProbabilityMeasure E` is induced by the full
weak-dual coordinate map. -/
private theorem topology_eq_induced_weakDual_coordinates :
    (inferInstance : TopologicalSpace (ProbabilityMeasure E)) =
      TopologicalSpace.induced
        (fun μ : ProbabilityMeasure E ↦
          fun f : BoundedContinuousFunction E ℝ≥0 ↦ μ.toWeakDualBCNN f)
        Pi.topologicalSpace := by
  -- rewrite the weak topology through `toFiniteMeasure` and `toWeakDualBCNN`,
  -- then identify the target weak-dual topology with the induced product topology of coordinate
  -- evaluation.
  let g : ProbabilityMeasure E → BoundedContinuousFunction E ℝ≥0 → ℝ≥0 :=
    fun μ f ↦ μ.toWeakDualBCNN f
  calc
    (inferInstance : TopologicalSpace (ProbabilityMeasure E))
      = TopologicalSpace.induced ProbabilityMeasure.toFiniteMeasure inferInstance := by
          rfl
    _ = TopologicalSpace.induced ProbabilityMeasure.toFiniteMeasure
          (TopologicalSpace.induced FiniteMeasure.toWeakDualBCNN inferInstance) := by
          rfl
    _ = TopologicalSpace.induced
          (fun μ : ProbabilityMeasure E ↦ FiniteMeasure.toWeakDualBCNN (μ.toFiniteMeasure))
          inferInstance := by
          rw [induced_compose]
          refine congrArg
            (fun h : ProbabilityMeasure E →
                WeakDual ℝ≥0 (BoundedContinuousFunction E ℝ≥0) =>
              TopologicalSpace.induced h inferInstance) ?_
          funext μ
          rfl
    _ = TopologicalSpace.induced (fun μ : ProbabilityMeasure E ↦ μ.toWeakDualBCNN)
          inferInstance := by
          rfl
    _ = TopologicalSpace.induced (fun μ : ProbabilityMeasure E ↦ μ.toWeakDualBCNN)
          (TopologicalSpace.induced
            (fun φ : WeakDual ℝ≥0 (BoundedContinuousFunction E ℝ≥0) ↦
              fun f ↦ φ f)
            Pi.topologicalSpace) := by
          rfl
    _ = TopologicalSpace.induced g Pi.topologicalSpace := by
          rw [induced_compose]
          rfl

/-- The weak topology on `ProbabilityMeasure E` is generated by finite
intersections of scalar weak-dual coordinate preimages. -/
private theorem topology_eq_generateFrom_weakDual_cylinders :
    (inferInstance : TopologicalSpace (ProbabilityMeasure E)) =
      TopologicalSpace.generateFrom
        ((fun t : Set (BoundedContinuousFunction E ℝ≥0 → ℝ≥0) ↦
            (fun μ : ProbabilityMeasure E ↦ fun f ↦ μ.toWeakDualBCNN f) ⁻¹' t) ''
          { t | ∃ u : BoundedContinuousFunction E ℝ≥0 → Set ℝ≥0,
              ∃ i : Finset (BoundedContinuousFunction E ℝ≥0),
                (∀ f ∈ i, IsOpen (u f)) ∧ t = Set.pi (↑i) u }) := by
  -- combine the induced weak-coordinate description with the standard
  -- `generateFrom` presentation of the product topology on the coordinate space.
  rw [topology_eq_induced_weakDual_coordinates (E := E)]
  rw [pi_eq_generateFrom, induced_generateFrom_eq]

/-- For a second-countable weak topology, finite weak-dual coordinate cylinders generate its
Borel sigma-algebra. -/
private theorem borel_eq_generateFrom_weakDual_cylinders
    [SecondCountableTopology (ProbabilityMeasure E)] :
    borel (ProbabilityMeasure E) =
      MeasurableSpace.generateFrom
        ((fun t : Set (BoundedContinuousFunction E ℝ≥0 → ℝ≥0) ↦
            (fun μ : ProbabilityMeasure E ↦ fun f ↦ μ.toWeakDualBCNN f) ⁻¹' t) ''
          { t | ∃ u : BoundedContinuousFunction E ℝ≥0 → Set ℝ≥0,
              ∃ i : Finset (BoundedContinuousFunction E ℝ≥0),
                (∀ f ∈ i, IsOpen (u f)) ∧ t = Set.pi (↑i) u }) := by
  -- second countability upgrades the established topological subbasis description
  -- directly to the Borel sigma-algebra generated by the same coordinate cylinders.
  simpa using
    (borel_eq_generateFrom_of_subbasis
      (s :=
        ((fun t : Set (BoundedContinuousFunction E ℝ≥0 → ℝ≥0) ↦
            (fun μ : ProbabilityMeasure E ↦ fun f ↦ μ.toWeakDualBCNN f) ⁻¹' t) ''
          { t | ∃ u : BoundedContinuousFunction E ℝ≥0 → Set ℝ≥0,
              ∃ i : Finset (BoundedContinuousFunction E ℝ≥0),
                (∀ f ∈ i, IsOpen (u f)) ∧ t = Set.pi (↑i) u }))
      topology_eq_generateFrom_weakDual_cylinders)

/-- For a second-countable weak topology, the weak Borel sigma-algebra is contained in the
inherited Giry sigma-algebra, since each finite cylinder generator is Giry measurable. -/
private theorem borel_le_comap_toMeasure_of_secondCountable
    [SecondCountableTopology (ProbabilityMeasure E)] :
    borel (ProbabilityMeasure E) ≤
      MeasurableSpace.comap (fun μ : ProbabilityMeasure E ↦ (μ : Measure E))
        (inferInstance : MeasurableSpace (Measure E)) := by
  -- rewrite the weak Borel sigma-algebra as a coordinate `generateFrom`, then
  -- prove measurability of each finite cylinder by assembling the already proved coordinate maps.
  rw [borel_eq_generateFrom_weakDual_cylinders (E := E)]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨t, ⟨u, i, hi, rfl⟩, rfl⟩
  have hcoords :
      @Measurable (ProbabilityMeasure E) (BoundedContinuousFunction E ℝ≥0 → ℝ≥0)
        (MeasurableSpace.comap (fun μ : ProbabilityMeasure E ↦ (μ : Measure E))
          (inferInstance : MeasurableSpace (Measure E)))
        inferInstance
        (fun μ ↦ fun f ↦ μ.toWeakDualBCNN f) := by
    -- measurability into the product space is equivalent to measurability of every
    -- scalar coordinate, already handled by `measurable_comap_toMeasure_weakDual_apply`.
    rw [measurable_pi_iff]
    intro f
    simpa using measurable_comap_toMeasure_weakDual_apply (E := E) f
  exact MeasurableSet.preimage
    (MeasurableSet.pi i.countable_toSet fun f hf ↦ (hi f hf).measurableSet)
    hcoords

/-- The weak Borel sigma-algebra is contained in the inherited Giry
sigma-algebra on `ProbabilityMeasure E`. -/
private theorem borel_le_comap_toMeasure :
    borel (ProbabilityMeasure E) ≤
      MeasurableSpace.comap (fun μ : ProbabilityMeasure E ↦ (μ : Measure E))
        (inferInstance : MeasurableSpace (Measure E)) := by
  -- the remaining input is exactly the second-countability bridge isolated above.
  exact borel_le_comap_toMeasure_of_secondCountable (E := E)

/-- On a separable pseudometric Borel space, the inherited Giry sigma-algebra on probability
measures is the Borel sigma-algebra of weak convergence. -/
instance instBorelSpace : BorelSpace (ProbabilityMeasure E) where
  measurable_eq := by
    refine le_antisymm ?_ borel_le_comap_toMeasure
    -- Measurability of every evaluation yields the Giry-to-Borel inclusion.
    have hcoe :
        @Measurable (ProbabilityMeasure E) (Measure E)
          (borel (ProbabilityMeasure E)) inferInstance (fun μ ↦ (μ : Measure E)) :=
      Measure.measurable_of_measurable_coe _ fun A hA ↦ measurable_borel_apply hA
    exact hcoe.comap_le

/-- On a separable pseudometric Borel space, the pullback of the random-measure sigma-algebra
along the inclusion of probability measures into boundedly finite measures agrees with the
Borel sigma-algebra of weak convergence. -/
theorem comap_toBoundedlyFiniteMeasure_eq_borel :
    MeasurableSpace.comap ProbabilityMeasure.toBoundedlyFiniteMeasure
      (randomMeasureMeasurableSpace E) =
        borel (ProbabilityMeasure E) :=
  comap_toBoundedlyFiniteMeasure_eq_comap_toMeasure.trans (instBorelSpace (E := E)).measurable_eq

end MeasureTheory.ProbabilityMeasure
