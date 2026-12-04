module

public import ReasLib.Optimization.LineSearch.Profile
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Operations

public section

namespace LineSearch

universe u

variable {E : Type u} [Add E] [SMul ℝ E]

/-- A polynomial `p` interpolates the line-search profile of `f` from `x` along `d`
on `samplePoints` when its evaluation agrees with that profile at every sampled step size. -/
@[expose]
def InterpolatesOn (f : E → ℝ) (x d : E) (p : Polynomial ℝ)
    (samplePoints : Finset ℝ) : Prop :=
  Set.EqOn (fun α ↦ p.eval α) (LineSearch.profile f x d) (samplePoints : Set ℝ)

/-- Evaluating an interpolating polynomial at a sampled step size recovers the
line-search profile value at that step. -/
theorem InterpolatesOn.eval_eq
    {f : E → ℝ} {x d : E} {p : Polynomial ℝ} {samplePoints : Finset ℝ}
    (h : InterpolatesOn f x d p samplePoints) {α : ℝ} (hα : α ∈ samplePoints) :
    p.eval α = LineSearch.profile f x d α :=
  h hα

/-- Interpolation on a finite sample is equivalent to the equations
`p.eval α = f (x + α • d)` at all sampled step sizes. -/
theorem interpolatesOn_iff (f : E → ℝ) (x d : E) (p : Polynomial ℝ)
    (samplePoints : Finset ℝ) :
    InterpolatesOn f x d p samplePoints ↔
      ∀ ⦃α : ℝ⦄, α ∈ samplePoints → p.eval α = f (x + α • d) :=
  Iff.rfl

end LineSearch
