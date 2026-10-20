module
public import ReasLib.MeasureTheory.MeasurableSpace.Cardinality
public import ReasLib.MeasureTheory.NullMeasurable
public import ReasLib.MeasureTheory.Lebesgue

@[expose] public section

/- exists_notMeasurableSet_real
By cardinality, there exists a subset of `ℝ` that is not measurable. -/
#check (MeasurableSpace.exists_notMeasurableSet_real :
  ∃ E : Set ℝ, ¬ MeasurableSet E)

/- exists_zeroMeasure_notMeasurableSet_of_not_isComplete
If a measure is not complete, then there exists a measure-zero set that is not measurable. -/
#check (MeasureTheory.Measure.exists_zeroMeasure_notMeasurableSet_of_not_isComplete :
  ∀ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α),
    ¬ μ.IsComplete → ∃ E : Set α, μ E = 0 ∧ ¬ MeasurableSet E)

/- isCaratheodory_of_measure_eq_zero
Any measure-zero set is Carathéodory measurable for the outer measure induced by the same
measure. -/
#check (MeasureTheory.Measure.isCaratheodory_of_measure_eq_zero :
  ∀ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α},
    μ E = 0 → μ.toOuterMeasure.IsCaratheodory E)

/- isCaratheodory_implies_nullMeasurable_for_volume
For Lebesgue outer measure on `ℝ`, Carathéodory measurability implies null measurability
for the associated measure `volume`. -/
#check (MeasureTheory.Lebesgue.nullMeasurableSet_of_isCaratheodory :
  ∀ {E : Set ℝ},
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E →
      MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ))

/- nonNullMeasurable_of_notAEEq_any_measurable_for_volume
A set that is not almost-everywhere equal to any measurable set is not null measurable for
Lebesgue volume. -/
#check (MeasureTheory.not_nullMeasurableSet_of_not_ae_eq_measurableSet
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) :
  ∀ {E : Set ℝ},
    (∀ t : Set ℝ, MeasurableSet t →
      ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) →
    ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ))

/- exists_nonNullMeasurableSet_for_volume_of_exists_notAEEq
A witness that is not almost-everywhere equal to any measurable set yields a global witness
that is not null measurable for Lebesgue volume. -/
#check (MeasureTheory.exists_not_nullMeasurableSet_of_exists_not_ae_eq_measurableSet
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) :
  (∃ E : Set ℝ,
    ∀ t : Set ℝ, MeasurableSet t →
      ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) →
  ∃ E : Set ℝ,
    ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ))

/- exists_nonNullMeasurableSet_volume_Icc_real
Vitali-type bounded witness in `Set.Icc (0 : ℝ) 1`
that is not null measurable for Lebesgue measure. -/
#check (exists_nonNullMeasurableSet_volume_Icc_real :
  ∃ E : Set ℝ,
    E ⊆ Set.Icc (0 : ℝ) 1 ∧
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ))
