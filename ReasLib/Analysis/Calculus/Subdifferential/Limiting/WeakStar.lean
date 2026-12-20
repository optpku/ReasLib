/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Basic

/-!
# Weak-star sequential limiting subgradients

For a real-valued function on a real normed space, this construction takes
weak-star limits of sequences of continuous linear Fréchet subgradients
along points converging to the base point with matching objective-value
convergence. The norm-sequential limiting subdifferential is contained in
the weak-star-sequential one by continuity of the map to the weak dual.
-/

@[expose] public section

section

open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}


/- Value-attentive weak-star-sequential limiting subdifferentials of a real-valued function.
This explicit sequence construction makes no claim about arbitrary weak-star closure. -/
def weakStarLimitingSubdifferentialAt (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {p | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
    Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) ∧
    ∃ q : ℕ → StrongDual ℝ E,
      Tendsto (fun n => StrongDual.toWeakDual (q n)) atTop (𝓝 (StrongDual.toWeakDual p)) ∧
      ∀ n, q n ∈ frechetSubdifferentialAt f (u n)}

theorem strongLimitingSubdifferentialAt_subset_weakStarLimitingSubdifferentialAt (f : E → ℝ) (x : E) :
    strongLimitingSubdifferentialAt f x ⊆ weakStarLimitingSubdifferentialAt f x := by
  rintro p ⟨u,hu,hfu,q,hq,hm⟩
  exact ⟨u,hu,hfu,q,NormedSpace.Dual.toWeakDual_continuous.continuousAt.tendsto.comp hq,hm⟩
