/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Indicator reformulation of inequality constraints

`indicatorReformulationObjective` represents a real-valued objective with finitely
many real-valued inequality constraints as a single extended-real objective.
Each constraint contributes zero on its feasible set and positive infinity
elsewhere. The resulting objective agrees with the original at every feasible
point and takes value positive infinity whenever any constraint is violated.
-/

@[expose] public section

/-- For a real-valued objective `f₀` and
real-valued constraint functions `f₁, …, f_m` on `ℝ^n`, with `Cᵢ = {x | fᵢ x ≤ 0}`, the
constrained program is represented by the extended-real-valued function
`x ↦ f₀ x + ∑ i, δ(x | Cᵢ)`. -/
noncomputable def indicatorReformulationObjective {n m : ℕ}
    (f₀ : (Fin n → ℝ) → ℝ) (constraints : Fin m → (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → EReal :=
  by
  classical
  exact fun x => (f₀ x : EReal) + ∑ i : Fin m,
    if x ∈ {y : Fin n → ℝ | constraints i y ≤ 0} then (0 : EReal) else ⊤
