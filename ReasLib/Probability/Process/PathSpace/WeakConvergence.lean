/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathSpace.Marginal
public import ReasLib.MeasureTheory.Measure.ProbabilityTight

/-!
# Weak convergence on continuous path space

A sequence of probability laws on continuous real paths converges
weakly to a given path law exactly when the sequence is tight and
every finite-dimensional marginal converges weakly to the corresponding
marginal of that law. Tightness supplies cluster laws, and continuity
of finite-time evaluation identifies their marginals and thus the laws
themselves.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Filter MeasureTheory
open scoped BrownianPathSpace Topology

namespace BrownianPathSpace

/-- The range of a weakly convergent sequence of path laws is tight. Adjoining the
limit gives a compact family whose tightness descends to the original range. -/
private theorem isTightMeasureSet_range_of_tendsto
    {P : ProbabilityMeasure BrownianPathSpace} {Pn : ℕ → ProbabilityMeasure BrownianPathSpace}
    (hweak : Tendsto Pn atTop (𝓝 P)) :
    IsTightMeasureSet (Set.range fun n ↦ (Pn n : Measure BrownianPathSpace)) := by
  rw [Set.range_comp' ProbabilityMeasure.toMeasure Pn]
  exact (ProbabilityMeasure.isTightMeasureSet_of_isCompact hweak.isCompact_insert_range).subset
    (Set.image_mono (Set.subset_insert _ _))

/-- A cluster law of a sequence with prescribed finite-dimensional marginal limits
is the path law with those marginals. -/
private theorem mapClusterPt_eq_of_marginals_tendsto
    (P : ProbabilityMeasure BrownianPathSpace) (Pn : ℕ → ProbabilityMeasure BrownianPathSpace)
    (hfd : ∀ n : ℕ, ∀ times : Fin (n + 1) → NNReal,
      Tendsto (fun k ↦ marginal (Pn k) times) atTop (𝓝 (marginal P times)))
    {Q : ProbabilityMeasure BrownianPathSpace} (hQ : MapClusterPt Q atTop Pn) :
    Q = P := by
  refine ext_probabilityMeasure ?_
  intro n times
  have hQmarg : Tendsto (fun μ ↦ marginal μ times) (𝓝 Q) (𝓝 (marginal Q times)) :=
    (continuous_marginal times).continuousAt
  have hPmarg :
      Tendsto (fun μ ↦ marginal μ times) (Filter.map Pn atTop) (𝓝 (marginal P times)) := by
    simpa only [Tendsto, Filter.map_map, Function.comp_def] using hfd n times
  -- On the cluster filter, both marginal limits hold.
  exact tendsto_nhds_unique' hQ (hQmarg.mono_left inf_le_left) (hPmarg.mono_left inf_le_right)

/-- For probability laws on continuous real paths on `[0, ∞)`, convergence of all
finite-dimensional marginals together with tightness of the sequence is equivalent to weak
convergence to the target law. -/
-- Continuous tuple evaluation gives marginal convergence, and compactness of the sequence
-- with its limit gives tightness. Conversely, Prokhorov compactness gives cluster laws,
-- which the finite-dimensional marginals identify with the target law.
theorem tendsto_iff_marginals_tendsto_and_tight
    (P : ProbabilityMeasure BrownianPathSpace) (Pn : ℕ → ProbabilityMeasure BrownianPathSpace) :
    ((∀ n : ℕ, ∀ times : Fin (n + 1) → NNReal,
        Tendsto (fun k ↦ marginal (Pn k) times) atTop (𝓝 (marginal P times))) ∧
      IsTightMeasureSet (Set.range fun n ↦ (Pn n : Measure BrownianPathSpace))) ↔
        Tendsto Pn atTop (𝓝 P) := by
  constructor
  · rintro ⟨hfd, htight⟩
    rw [Set.range_comp' ProbabilityMeasure.toMeasure Pn] at htight
    have hcompact : IsCompact (closure (Set.range Pn)) :=
      isCompact_closure_of_isTightMeasureSet (S := Set.range Pn) htight
    refine hcompact.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
    · exact Filter.Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩
    · intro Q _ hQ
      exact mapClusterPt_eq_of_marginals_tendsto P Pn hfd hQ
  · intro hweak
    refine ⟨?_, isTightMeasureSet_range_of_tendsto hweak⟩
    intro n times
    exact (continuous_marginal times).continuousAt.tendsto.comp hweak

end BrownianPathSpace
