module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Topology.Instances.Real.Lemmas

public section

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

-- Proof sketch: each Birkhoff sum is measurable by the recursive formula
-- `S_{n+1}(ω) = X₀(ω) + S_n(τ ω)`.
/-- The orbit partial sums `ω ↦ birkhoffSum τ X₀ n ω` are measurable for every `n` whenever `τ`
and `X₀` are measurable. -/
theorem measurable_birkhoffSum {τ : Ω → Ω} (hτ : Measurable τ) {X₀ : Ω → ℝ}
    (hX₀ : Measurable X₀) (n : ℕ) : Measurable (fun ω ↦ birkhoffSum τ X₀ n ω) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show (fun ω ↦ birkhoffSum τ X₀ (n + 1) ω)
          = fun ω ↦ X₀ ω + birkhoffSum τ X₀ n (τ ω) by
            funext ω
            exact birkhoffSum_succ_apply' τ X₀ n ω]
      exact hX₀.add (ih.comp hτ)
