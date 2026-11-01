module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check (_root_.strongDualSubdifferential :
  (E → EReal) → E → Set (StrongDual ℝ E))

/- Theorem 3.1: the continuous-dual subdifferential consists of the continuous functionals whose
underlying algebraic functionals belong to the subdifferential. -/
#check (_root_.mem_strongDualSubdifferential :
  ∀ {f : E → EReal} {x : E} {g : StrongDual ℝ E},
    g ∈ ∂ₛ f(x) ↔ (g : Module.Dual ℝ E) ∈ ∂ f(x))

/- Theorem 3.1 (1): the continuous-dual subdifferential is closed. -/
#check (_root_.isClosed_subdifferential :
  ∀ (f : E → EReal) (x : E), IsClosed (∂ₛ f(x)))

/- Theorem 3.1 (2): the continuous-dual subdifferential is convex. -/
#check (_root_.convex_strongDualSubdifferential :
  ∀ (f : E → EReal) (x : E), Convex ℝ (∂ₛ f(x)))

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

#check (_root_.strongDualSubdifferential_eq_image_subdifferential :
  ∀ (f : E → EReal) (x : E),
    ∂ₛ f(x) =
      (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
        ∂ f(x))

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

#check (_root_.euclideanSubdifferential : (E → EReal) → E → Set E)

#check (_root_.mem_euclideanSubdifferential_iff :
  ∀ {f : E → EReal} {x z : E},
    z ∈ euclideanSubdifferential f x ↔
      InnerProductSpace.toDualMap ℝ E z ∈ strongDualSubdifferential f x)

end
