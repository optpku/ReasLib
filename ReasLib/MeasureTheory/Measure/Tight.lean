module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Polish

public section

namespace MeasureTheory.Measure

universe u

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]

/-- For a finite Borel measure `μ` on a Polish space and any positive real tolerance `ε`,
there is a compact set whose complement has `μ`-mass strictly less than `ENNReal.ofReal ε`. -/
theorem exists_isCompact_measure_compl_lt (μ : Measure E) [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) : ∃ K : Set E, IsCompact K ∧ μ (Kᶜ) < ENNReal.ofReal ε := by
  have hμ : IsTightMeasureSet ({μ} : Set (Measure E)) := isTightMeasureSet_singleton
  have hhalf : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨K, hK, hKμ⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hμ) (ENNReal.ofReal (ε / 2)) hhalf
  exact ⟨K, hK, (hKμ μ (by simp)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self_iff.mpr hε))⟩

end MeasureTheory.Measure
