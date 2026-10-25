/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual

@[expose] public section

open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}


/-- Value-attentive weak-star-sequential limiting subdifferentials of a real-valued function.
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
