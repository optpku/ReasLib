import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_12
import ReasLib.Analysis.Convex.SubdifferentialGradient

-- Declarations for this item will be appended below by the statement pipeline.

open InnerProductSpace (toDual)
open scoped Topology Gradient

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Theorem 3.13 characterizes the continuous-dual subdifferential through the gradient functional represented by toDual. -/

/-- An interior point of the finite domain of a convex extended-real-valued function has a
nonempty continuous-dual subdifferential. -/
private lemma strongDualSubdifferential_nonempty_at_interiorFiniteDomain
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    Set.Nonempty (∂ₛf(x)) := by
  have hproper : IsProperExtendedRealFunction f :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain f x hconvex hx
  have hx_effective : x ∈ interior (effective_domain f) := by
    have h_ne_bot : ∀ y : E, f y ≠ ⊥ := hproper.ne_bot
    simpa [finite_domain_eq_effective_domain h_ne_bot] using hx
  exact strongDualSubdifferential_nonempty_at_interior_point f hconvex hx_effective

/- eq_toDualGradient_of_memStrongDualSubdifferential_of_isDifferentiableAt -/
#check (_root_.eq_toDualGradient_of_memStrongDualSubdifferential_of_isDifferentiableAt :
  ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hdiff : is_differentiable_at f x) {g : StrongDual ℝ E}
    (hg : g ∈ ∂ₛf(x)),
    g = toDual ℝ E (∇ (fun y ↦ (f y).toReal) x))

/- existsStrongDualSubgradient_withDirectionalDerivativeEq_apply_ofSubsingleton -/
#check (_root_.exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton :
  ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) (hunique : (∂ₛf(x)).Subsingleton),
    ∃ g ∈ ∂ₛf(x), ∀ d : E, directional_derivative f x d = (g d : EReal))

/- hasLineDerivAt_toReal_of_directionalDerivativeEq_apply -/
#check (_root_.hasLineDerivAt_toReal_of_directionalDerivativeEq_apply :
  ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) {g : StrongDual ℝ E}
    (hdir : ∀ d : E, directional_derivative f x d = (g d : EReal)) (v : E),
    HasLineDerivAt ℝ (fun y ↦ (f y).toReal) (g v) x v)

/- hasFDerivAt_toReal_of_directionalDerivativeEq_apply -/
#check (_root_.hasFDerivAt_toReal_of_directionalDerivativeEq_apply :
  ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) {g : StrongDual ℝ E}
    (hdir : ∀ d : E, directional_derivative f x d = (g d : EReal)),
    HasFDerivAt (fun y ↦ (f y).toReal) g x)

/- subdifferential_eq_singleton_gradient_of_differentiableAt -/
#check (_root_.subdifferential_eq_singleton_gradient_of_differentiableAt :
  ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hdiff : is_differentiable_at f x),
    ∂ₛf(x) = {toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)})

/- differentiableAt_and_subdifferential_eq_singleton_gradient_of_unique_subgradient -/
#check (_root_.StrongDualSubdifferential.differentiableAt_and_eq_singleton :
  ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f))
    (hunique : (∂ₛf(x)).Subsingleton),
    is_differentiable_at f x ∧ ∂ₛf(x) =
      {toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)})

/- strongDualSubdifferential_subsingleton_iff_is_differentiable_at -/
#check (_root_.strongDualSubdifferential_subsingleton_iff_is_differentiable_at :
  ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)),
    (∂ₛf(x)).Subsingleton ↔ is_differentiable_at f x)

/- subdifferential_eq_singleton_gradient_iff_is_differentiable_at -/
#check (_root_.subdifferential_eq_singleton_gradient_iff_is_differentiable_at :
  ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)),
    ∂ₛf(x) = {toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)} ↔
      is_differentiable_at f x)

end
