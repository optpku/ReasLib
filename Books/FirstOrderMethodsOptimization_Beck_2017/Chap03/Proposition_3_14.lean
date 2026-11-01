import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13
import ReasLib.Analysis.Convex.SubdifferentialGradient
import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient
import ReasLib.Analysis.Convex.Subdifferential.InnerProduct

-- Declarations for this item will be appended below by the statement pipeline.

open InnerProductSpace (toDual toDualMap)
open scoped Gradient

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 3.14 is `source-facing` on the Euclidean/vector side of the chapter API. The owner
subdifferential remains `subdifferentialAt`, but the textbook statement is formulated through the
canonical bridge `euclideanSubdifferentialAt` and the gradient `∇ f x`, not through a strong-dual
`fderiv` surface. -/

-- Proof sketch: Theorem 3.13 already supplies the owner-level pattern for this chapter: the
-- forward direction identifies the unique subgradient with the gradient, while the converse starts
-- from uniqueness of an a priori subgradient and concludes differentiability together with
-- identification of that subgradient. This file states the corresponding Euclidean/vector-side
-- bridge specialized to everywhere-finite convex functions.
/- Proposition 3.14 (1): if a convex real-valued function on a finite-dimensional inner-product
space is differentiable at `x`, then its Euclidean/vector-side subdifferential at `x` is the
singleton containing the gradient `∇ f x`. -/
#check (euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt :
  {f : E → ℝ} → (hf : ConvexOn ℝ Set.univ f) → {x : E} →
    DifferentiableAt ℝ f x → euclideanSubdifferentialAt f x = {∇ f x})

/- Proposition 3.14 (2): if a convex real-valued function on a finite-dimensional inner-product
space has Euclidean/vector-side subdifferential `{g}` at `x`, then the function is differentiable
at `x` and `g` is the gradient `∇ f x`. -/
#check (Euclidean.differentiableAt_and_eq_gradient_of_singleton :
  {f : E → ℝ} → (hf : ConvexOn ℝ Set.univ f) → {x g : E} →
    euclideanSubdifferentialAt f x = {g} →
      DifferentiableAt ℝ f x ∧ g = ∇ f x)

/- Proposition 3.14 packaged as the Euclidean singleton criterion: for a convex real-valued
function, differentiability at `x` is equivalent to the Euclidean/vector-side subdifferential
being the singleton containing `∇ f x`. -/
#check (euclideanSubdifferentialAt_eq_singleton_gradient_iff_differentiableAt :
  {f : E → ℝ} → (hf : ConvexOn ℝ Set.univ f) → {x : E} →
    euclideanSubdifferentialAt f x = {∇ f x} ↔ DifferentiableAt ℝ f x)

end
