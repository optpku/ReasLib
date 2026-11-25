module

public import ReasLib.Probability.Process.Basic
public import Mathlib.Probability.Process.Adapted

public section

open MeasureTheory

universe u v w

variable {I : Type u} {Ω : Type v} [mΩ : MeasurableSpace Ω]
variable {E : Type w} [MeasurableSpace E]

variable [Preorder I]
variable {X : I → Ω → E}

/-- A stochastic process is adapted to the top filtration. -/
theorem IsStochasticProcess.adapted_top (hX : IsStochasticProcess X) :
    Adapted (⊤ : Filtration I mΩ) X := by
  intro t
  exact hX t

/-- For the top filtration, adaptedness is exactly coordinatewise measurability of the
process. -/
theorem isStochasticProcess_iff_adapted_top (X : I → Ω → E) :
    IsStochasticProcess X ↔ Adapted (⊤ : Filtration I mΩ) X := by
  constructor
  · exact IsStochasticProcess.adapted_top
  · intro hX t
    exact hX t
