module

public import ReasLib.Analysis.Calculus.Gradient.Hessian

public section

open scoped Gradient

universe u

namespace OptimizationOracle

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The first-order oracle returns the objective value and gradient at each query point,
given that the gradient represents the derivative at every point. -/
@[expose] noncomputable def firstOrder (f : E → ℝ)
    (_hgradient : ∀ x : E, HasGradientAt f (∇ f x) x) : E → ℝ × E :=
  fun x ↦ (f x, ∇ f x)

/-- At a query point `x`, the first-order oracle gives the pair `(f x, ∇ f x)`. -/
theorem firstOrder_apply (f : E → ℝ) (hgradient : ∀ x : E, HasGradientAt f (∇ f x) x)
    (x : E) : firstOrder f hgradient x = (f x, ∇ f x) :=
  rfl

/-- The second-order oracle returns the objective value, gradient, and operator-valued Hessian
at each query point, given that the gradient and its Fréchet derivative are valid everywhere. -/
@[expose] noncomputable def secondOrder (f : E → ℝ)
    (_hgradient : ∀ x : E, HasGradientAt f (∇ f x) x)
    (_hhessian : ∀ x : E, HasFDerivAt (∇ f) (_root_.hessian f x) x) :
    E → ℝ × E × (E →L[ℝ] E) :=
  fun x ↦ (f x, ∇ f x, _root_.hessian f x)

/-- At a query point `x`, the second-order oracle gives the tuple `(f x, ∇ f x, hessian f x)`. -/
theorem secondOrder_apply (f : E → ℝ) (hgradient : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hhessian : ∀ x : E, HasFDerivAt (∇ f) (_root_.hessian f x) x) (x : E) :
    secondOrder f hgradient hhessian x = (f x, ∇ f x, _root_.hessian f x) :=
  rfl

end OptimizationOracle
