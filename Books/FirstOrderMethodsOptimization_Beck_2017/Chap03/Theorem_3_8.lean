module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
public import ReasLib.Analysis.Convex.DirectionalDerivative

@[expose] public section

universe u

open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper theorem: the stronger finite-domain interior hypothesis also yields a finite directional
derivative witness. -/
#check (_root_.exists_real_has_directional_derivative_at_of_convex_interior_point :
  ∀ (f : E → EReal) (x d : E), is_convex_function f →
    x ∈ interior (finite_domain f) →
    ∃ ℓ : ℝ, has_directional_derivative_at f x d (ℓ : EReal))

/- Theorem 3.8: if `f` is a proper convex extended-real-valued function and `x` lies in the
interior of `effective_domain f`, then for every direction `d` there is a finite real number that
is the directional derivative of `f` at `x` along `d`. -/
#check (_root_.exists_real_has_directional_derivative_at_of_proper_convex :
  ∀ (f : E → EReal) (x d : E) [IsProperExtendedRealFunction f], is_convex_function f →
    x ∈ interior (effective_domain f) →
    ∃ ℓ : ℝ, has_directional_derivative_at f x d (ℓ : EReal))

@[deprecated exists_real_has_directional_derivative_at_of_proper_convex (since := "2026-10-18")] alias exists_real_has_directional_derivative_at_of_proper_convex_interior_point := exists_real_has_directional_derivative_at_of_proper_convex

end

end
