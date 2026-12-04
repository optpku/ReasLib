module

public import Mathlib.Topology.Instances.EReal.Lemmas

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
