module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Optimization.LineSearch.Profile

public section

universe u

variable {E : Type u}

/-- A local gradient witness for `f` at the ray point `x + t • d` computes the derivative of the
line-search objective as the gradient pairing with the search direction. -/
theorem HasGradientAt.deriv_lineSearchObjective_apply
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g x d : E} {t : ℝ} (hGrad : HasGradientAt f g (x + t • d)) :
    deriv (LineSearch.profile f x d) t = inner ℝ g d := by
  change deriv (f ∘ fun s : ℝ ↦ x + s • d) t = inner ℝ g d
  have hRay : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  simpa [InnerProductSpace.toDual_apply_apply] using
    (hGrad.hasFDerivAt.comp_hasDerivAt t hRay).deriv

/-- If `f` is differentiable at the ray point `x + t • d`, the derivative of the
line-search profile at `t` is the pairing of the gradient there with `d`. -/
theorem deriv_lineSearchObjective_apply
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x d : E) (t : ℝ) (hDiff : DifferentiableAt ℝ f (x + t • d)) :
    deriv (LineSearch.profile f x d) t =
      inner ℝ (gradient f (x + t • d)) d := by
  simpa using hDiff.hasGradientAt.deriv_lineSearchObjective_apply
