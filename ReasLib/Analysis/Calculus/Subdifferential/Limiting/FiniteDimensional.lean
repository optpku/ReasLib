/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.WeakStar
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}


theorem strongLimitingSubdifferentialAt_eq_weakStarLimitingSubdifferentialAt_of_finiteDimensional [FiniteDimensional ℝ E] (f : E → ℝ) (x : E) :
    strongLimitingSubdifferentialAt f x = weakStarLimitingSubdifferentialAt f x := by
  apply Subset.antisymm (strongLimitingSubdifferentialAt_subset_weakStarLimitingSubdifferentialAt f x)
  rintro p ⟨u,hu,hfu,q,hq,hm⟩
  letI : FiniteDimensional ℝ (WeakDual ℝ E) :=
    FiniteDimensional.of_injective (WeakDual.toStrongDual.toLinearMap)
      WeakDual.toStrongDual.injective
  have hc : Continuous (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) :=
    ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)).toLinearMap).continuous_of_finiteDimensional
  exact ⟨u,hu,hfu,q,hc.continuousAt.tendsto.comp hq,hm⟩
