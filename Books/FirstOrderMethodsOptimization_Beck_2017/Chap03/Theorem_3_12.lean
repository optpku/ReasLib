module

public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
public import ReasLib.Analysis.Calculus.DirectionalDerivative

@[expose] public section

universe u

open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → EReal} {x : E}

/- Theorem 3.12: a line derivative of the real-valued restriction at an interior point of the
finite domain gives the extended-real directional derivative with the same value. -/
#check (_root_.has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt :
  ∀ (hx : x ∈ interior (finite_domain f)) {d : E} {ℓ : ℝ},
    HasLineDerivAt ℝ (fun y ↦ (f y).toReal) ℓ x d →
      has_directional_derivative_at f x d (ℓ : EReal))

/- Theorem 3.12: at an interior point of the finite domain, evaluation of the Fréchet derivative
of the real-valued restriction gives the extended-real directional derivative in every direction. -/
#check (_root_.directional_derivative_eq_of_mem_interior_of_hasFDerivAt :
  ∀ {g : StrongDual ℝ E} (hx : x ∈ interior (finite_domain f)),
    HasFDerivAt (fun y ↦ (f y).toReal) g x →
      ∀ d : E, directional_derivative f x d = (g d : EReal))

end
