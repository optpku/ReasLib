module

public import ReasLib.Probability.Process.PathSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

open scoped Topology

namespace BrownianPathSpace

/-- The supremum of the signed values of a continuous real path on `[0, 1]`. -/
noncomputable def supOnUnitInterval (ω : BrownianPathSpace) : ℝ :=
  sSup (Set.range (ω.restrict (Set.Icc (0 : NNReal) 1)))

/-- If a path starts at `0`, then its supremum on `[0, 1]` is nonnegative. -/
theorem supOnUnitInterval_nonneg {ω : BrownianPathSpace} (hω : ω 0 = 0) :
    0 ≤ supOnUnitInterval ω := by
  rw [supOnUnitInterval]
  -- Compactness bounds the path values from above, and time zero contributes the value zero.
  have hbdd : BddAbove ((↑ω) '' Set.Icc (0 : NNReal) 1) :=
    isCompact_Icc.bddAbove_image ω.continuous.continuousOn
  have hmem : 0 ∈ ((↑ω) '' Set.Icc (0 : NNReal) 1) := ⟨0, by simp, hω⟩
  simpa [Set.image_eq_range, ContinuousMap.restrict_apply] using le_csSup hbdd hmem

/-- The unit-interval supremum is the supremum of the range of path values on `[0, 1]`. -/
theorem supOnUnitInterval_spec (ω : BrownianPathSpace) :
    supOnUnitInterval ω = sSup (Set.range fun t : Set.Icc (0 : NNReal) 1 ↦ ω t) :=
  rfl

/-- The unit-interval supremum is continuous in the compact-open topology on path space. -/
theorem continuous_supOnUnitInterval : Continuous supOnUnitInterval := by
  -- The compact-open topology makes evaluation continuous in the path and time together.
  have hEval : Continuous (fun p : BrownianPathSpace × Set.Icc (0 : NNReal) 1 ↦ p.1 p.2) :=
    Continuous.eval continuous_fst (continuous_subtype_val.comp continuous_snd)
  -- Uniform closeness on the interval bounds the difference of the suprema.
  simpa only [Set.image_univ, ← supOnUnitInterval_spec] using
    (isCompact_univ : IsCompact (Set.univ : Set (Set.Icc (0 : NNReal) 1))).continuous_sSup
      (f := fun (ω : BrownianPathSpace) (t : Set.Icc (0 : NNReal) 1) ↦ ω t) hEval

/-- The unit-interval supremum is measurable for the Borel measurable spaces on the
compact-open path space and on the reals. -/
theorem measurable_supOnUnitInterval :
    @Measurable BrownianPathSpace ℝ (borel BrownianPathSpace) Real.measurableSpace
      supOnUnitInterval :=
  continuous_supOnUnitInterval.borel_measurable

end BrownianPathSpace
