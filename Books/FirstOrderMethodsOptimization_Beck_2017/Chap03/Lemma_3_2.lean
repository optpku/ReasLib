module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
public import Mathlib.Analysis.Convex.Deriv
public import ReasLib.Analysis.Convex.DirectionalDerivative

@[expose] public section

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper for Lemma 3.2: if a convex extended-real-valued function is finite at one interior
point of its finite domain, then it never takes the value `⊥`. -/
#check (_root_.valueNeBotOfMemInteriorFiniteDomain :
    ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)),
    ∀ y : E, f y ≠ ⊥)

/- Helper for Lemma 3.2: a right derivative of the finite-valued line restriction yields the
chapter directional derivative. -/
#check (_root_.hasDirectionalDerivativeAtOfHasDerivWithinAtIoi :
    ∀ (f : E → EReal) (x d : E) (hx : x ∈ interior (finite_domain f))
    {ℓ : ℝ}
    (hd : HasDerivWithinAt (fun t : ℝ ↦ (f (x + t • d)).toReal) ℓ (Set.Ioi 0) 0),
    has_directional_derivative_at f x d (ℓ : EReal))

/- Lemma 3.2: at an interior point of `finite_domain f`, every `y ∈ effective_domain f`
satisfies the directional-derivative lower bound in the direction `y - x`. -/
#check (_root_.value_ge_value_add_directional_derivative_at_interior_finite_domain :
    ∀ (f : E → EReal) (x y : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) (hy : y ∈ effective_domain f),
    f y ≥ f x + directional_derivative f x (y - x))

/- Source-facing bridge for Lemma 3.2: if `f` is convex, never takes the value `-∞`, and
`x` lies in the interior of its effective domain, every `y ∈ effective_domain f` satisfies
the affine lower bound in the direction `y - x`. -/
#check (_root_.value_ge_value_add_directional_derivative_of_mem_effective_domain :
    ∀ (f : E → EReal) (x y : E) (hconvex : is_convex_function f)
    (h_ne_bot : ∀ z, f z ≠ ⊥) (hx : x ∈ interior (effective_domain f))
    (hy : y ∈ effective_domain f),
    f y ≥ f x + directional_derivative f x (y - x))

end

end
