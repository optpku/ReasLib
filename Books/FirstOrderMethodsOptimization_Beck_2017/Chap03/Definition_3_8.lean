module
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.Module.Defs
public import ReasLib.Analysis.Calculus.DirectionalDerivative

@[expose] public section

universe u

open scoped Topology
open Filter

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/- Definition 3.8: directional convergence is convergence of the right-hand difference
quotients to the proposed extended-real value. -/
#check (has_directional_derivative_at : (E → EReal) → E → E → EReal → Prop)

/- Definition 3.8: the directional derivative is the right-hand limit of the difference
quotient. The book introduces it at interior points of the effective domain of a proper
function. -/
#check (directional_derivative : (E → EReal) → E → E → EReal)

/- Definition 3.8: convergence of the directional difference quotients identifies the
directional derivative with the limit. -/
#check (directional_derivative_eq_of_has_directional_derivative_at :
  ∀ {f : E → EReal} {x d : E} {ℓ : EReal},
    has_directional_derivative_at f x d ℓ → directional_derivative f x d = ℓ)

end

end
