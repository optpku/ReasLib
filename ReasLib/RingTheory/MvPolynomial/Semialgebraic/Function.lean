module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.WithBot

public section

universe u

namespace Function

/-- The real-coordinate graph of a `WithTop ℝ`-valued function. Input coordinates are indexed
by `some`, and the graph value is indexed by `none`. A value of `⊤` contributes no point. -/
@[expose] def finiteGraph {ι : Type u} (f : (ι → ℝ) → WithTop ℝ) : Set (Option ι → ℝ) :=
  {point | f (point ∘ some) = (point none : WithTop ℝ)}

/-- A point is on the finite graph exactly when its real value matches the function value. -/
theorem mem_finiteGraph {ι : Type u} {f : (ι → ℝ) → WithTop ℝ} {point : Option ι → ℝ} :
    point ∈ finiteGraph f ↔ f (point ∘ some) = (point none : WithTop ℝ) := by
  -- Unfold graph membership to the defining equality.
  rfl

/-- A `WithTop ℝ`-valued function is semialgebraic when its finite graph is semialgebraic. -/
@[expose] def isSemialgebraic {ι : Type u} [Finite ι] (f : (ι → ℝ) → WithTop ℝ) : Prop :=
  (finiteGraph f).isSemialgebraic

/-- Semialgebraicity of a function is equivalent to semialgebraicity of its finite graph. -/
theorem isSemialgebraic_iff {ι : Type u} [Finite ι] {f : (ι → ℝ) → WithTop ℝ} :
    isSemialgebraic f ↔ (finiteGraph f).isSemialgebraic := by
  -- Unfold function semialgebraicity to the property of its real graph.
  rfl

end Function
