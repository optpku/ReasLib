/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.WeakStar

/-!
# Limiting subdifferentials in finite dimensions

On a finite-dimensional real normed space, the strong and weak-star
limiting subdifferentials of a real-valued function coincide. The canonical
map from the weak dual to the strong dual is continuous in finite
dimensions, so a sequence of Fréchet subgradients converging in the
weak-star topology also converges in the norm topology.
-/

@[expose] public section

section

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
