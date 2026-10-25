/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Field.Basic

open scoped BigOperators

@[expose] public section

variable {m : ℕ} {α : Type*}
variable [PseudoMetricSpace α]

/-- The Fermat-Weber objective is the weighted finite sum of distances to indexed sites. -/
public def fermatWeberObjective
    (ω : Fin m → ℝ) (a : Fin m → α) :
    α → ℝ :=
  fun x ↦ ∑ i, ω i * dist x (a i)

/-- Evaluating the Fermat-Weber objective at `x` gives the weighted sum of the distances from `x`
to the sites `a i`. -/
@[simp] public theorem fermatWeberObjective_apply
    (ω : Fin m → ℝ) (a : Fin m → α) (x : α) :
    fermatWeberObjective ω a x = ∑ i, ω i * dist x (a i) :=
  rfl

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- In a seminormed additive commutative group, the Fermat-Weber objective is the weighted sum
of the norms of the differences from the sites. -/
@[simp] public theorem fermatWeberObjective_apply_eq_sum_norm
    (ω : Fin m → ℝ) (a : Fin m → E) (x : E) :
    fermatWeberObjective ω a x = ∑ i, ω i * ‖x - a i‖ := by
  simp [fermatWeberObjective, dist_eq_norm]

end SeminormedAddCommGroup

section Real

/-- On the real line with unit weights, the Fermat-Weber objective is the sum of absolute
deviations from the sites. -/
@[simp] public theorem fermatWeberObjective_one_apply_eq_sum_abs
    (a : Fin m → ℝ) (x : ℝ) :
    fermatWeberObjective (fun _ : Fin m ↦ (1 : ℝ)) a x = ∑ i, |x - a i| := by
  simpa using
    (fermatWeberObjective_apply_eq_sum_norm (fun _ : Fin m ↦ (1 : ℝ)) a x)

end Real

end
