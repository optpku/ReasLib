module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

public section

namespace MeasureTheory.Lp

/-- A real `L²` class has an analytic representative on `s` if it is realized by a
function `g : ℝ → ℝ` that satisfies `ContDiffOn ℝ ⊤ g s`. -/
@[expose] def HasAnalyticRepresentativeOn (μ : Measure ℝ) (s : Set ℝ)
    (f : Lp ℝ 2 μ) : Prop :=
  ∃ g : ℝ → ℝ, ∃ h_mem : MemLp g 2 μ,
    h_mem.toLp g = f ∧ ContDiffOn ℝ ⊤ g s

/-- A real `L²` class has an analytic representative on `s` exactly when a function
of finite `L²` norm realizes the class and is analytic on `s` in the `ContDiffOn` sense. -/
theorem hasAnalyticRepresentativeOn_iff (μ : Measure ℝ) (s : Set ℝ)
    (f : Lp ℝ 2 μ) :
    HasAnalyticRepresentativeOn μ s f ↔
      ∃ g : ℝ → ℝ, ∃ h_mem : MemLp g 2 μ,
        h_mem.toLp g = f ∧ ContDiffOn ℝ ⊤ g s := Iff.rfl

end MeasureTheory.Lp
