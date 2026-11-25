module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Martingale.BorelCantelli

public section

namespace MeasureTheory

/-- For an adapted process on a countable well-founded time order, the event of ever
entering a measurable set `t` is measurable at the first hit of a measurable subset
`s ⊆ t` from time `n`. Every finite stopping slice has already witnessed a hit of `t`. -/
theorem Adapted.measurableSet_exists_mem_at_hittingAfter
    {ι Ω E : Type*} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι] [Countable ι]
    {m : MeasurableSpace Ω} [MeasurableSpace E] {ℱ : Filtration ι m} {X : ι → Ω → E}
    (hX : Adapted ℱ X) {s t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (n : ι) :
    MeasurableSet[(hX.isStoppingTime_hittingAfter (n := n) hs).measurableSpace]
      {ω | ∃ i, X i ω ∈ t} := by
  let hτ := hX.isStoppingTime_hittingAfter (n := n) hs
  refine (hτ.measurableSet _).mpr ⟨?_, ?_⟩
  · have hUnion : {ω | ∃ i, X i ω ∈ t} = ⋃ i, X i ⁻¹' t := by
      ext ω
      simp
    rw [hUnion]
    exact MeasurableSet.iUnion fun i ↦ hX.measurable (i := i) ht
  · intro k
    have hSlice : {ω | hittingAfter X s n ω ≤ k} ⊆ {ω | ∃ i, X i ω ∈ t} := by
      intro ω hω
      obtain ⟨i, _, hi⟩ := hittingAfter_le_iff.mp hω
      exact ⟨i, hst hi⟩
    rw [Set.inter_eq_right.mpr hSlice]
    exact hτ.measurableSet_le k

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [hWF : WellFoundedLT ι]
  [hCount : Countable ι]
  {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ι m} {X : ι → Ω → ℝ}

/-- The first entrance time of an adapted process into `[K, ∞)` is a stopping time. -/
theorem Adapted.isStoppingTime_leastGE (hX : Adapted ℱ X) (K : ℝ) :
    IsStoppingTime ℱ (leastGE X K) :=
  hX.isStoppingTime_hittingAfter (n := ⊥) (measurableSet_Ici (a := K))

include hWF in
/-- The event that an adapted real-valued process on a countable time index ever
strictly exceeds `c` is measurable in the ambient σ-algebra. -/
theorem Adapted.measurableSet_exists_lt (hX : Adapted ℱ X) (c : ℝ) :
    MeasurableSet {ω | ∃ i, c < X i ω} := by
  have hUnion : {ω | ∃ i, c < X i ω} = ⋃ i, {ω | c < X i ω} := by
    ext ω
    simp
  rw [hUnion]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (hX.measurable (i := i))

include hCount in
/-- If the first entrance time into `[K, ∞)` is finite, the trajectory reaches at least
`K` at the entrance index. -/
theorem exists_ge_of_leastGE_ne_top (K : ℝ) {ω : Ω} (hτne : leastGE X K ω ≠ ⊤) :
    ∃ j, K ≤ X j ω :=
  ⟨(leastGE X K ω).untopA,
    hittingAfter_mem_set_of_ne_top (u := X) (s := Set.Ici K) (n := ⊥) (ω := ω) hτne⟩

/-- For an adapted real-valued process, the event of ever exceeding `K - 5` belongs to
the stopping-time σ-algebra at the first entrance into `[K, ∞)`. -/
theorem Adapted.measurableSet_exists_sub_five_lt_at_leastGE (hX : Adapted ℱ X) (K : ℝ) :
    MeasurableSet[(hX.isStoppingTime_leastGE K).measurableSpace]
      {ω | ∃ i, K - 5 < X i ω} := by
  have hst : Set.Ici K ⊆ Set.Ioi (K - 5) :=
    Set.Ici_subset_Ioi.mpr (sub_lt_self K (by norm_num))
  exact hX.measurableSet_exists_mem_at_hittingAfter measurableSet_Ici measurableSet_Ioi hst ⊥

end MeasureTheory
