import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19

/- The source singleton criterion uses the inner-product view, while the original target
criterion uses the Euclidean view. Check both interfaces without identifying their names. -/
open scoped Gradient

universe u

section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

example {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E}
    (hdiff : DifferentiableAt ℝ f x) :
    euclideanSubdifferentialAt f x = {∇ f x} :=
  euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt hf hdiff

example {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E}
    (hdiff : DifferentiableAt ℝ f x) :
    innerProductSubdifferentialAt f x = {∇ f x} :=
  source0_euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt hf hdiff

example {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x g : E}
    (hsub : innerProductSubdifferentialAt f x = {g}) :
    DifferentiableAt ℝ f x ∧ g = ∇ f x :=
  differentiableAt_and_eq_gradient_of_euclideanSubdifferentialAt_eq_singleton hf hsub

example {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E} :
    innerProductSubdifferentialAt f x = {∇ f x} ↔ DifferentiableAt ℝ f x :=
  source0_euclideanSubdifferentialAt_eq_singleton_gradient_iff_differentiableAt hf

end

#check differentiableAt_and_eq_gradient_of_singleton_subdifferential._simp_1_1
#check is_differentiable_at.eq_1
#check sum_subdifferential_subset_subdifferential_add_of_convex_effectiveDomain
#check subdifferential_add_eq_sum_subdifferential_of_proper_convex
