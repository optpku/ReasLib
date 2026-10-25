module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Calculus.ERealDifferentiability

@[expose] public section

universe u

section

variable {E : Type u}

#check (_root_.finite_domain : (E → EReal) → Set E)

/- Definition 3.10: a point lies in the finite domain when it lies in the effective domain and
the value is not `⊥`. -/
#check (_root_.mem_finite_domain :
  ∀ {f : E → EReal} {x : E}, x ∈ finite_domain f ↔ x ∈ effective_domain f ∧ f x ≠ ⊥)

#check (_root_.finite_domain_eq_effective_domain :
  ∀ {f : E → EReal}, (∀ x, f x ≠ ⊥) → finite_domain f = effective_domain f)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 3.10: an extended-real-valued function is differentiable at `x` when `x` lies in
the interior of its finite domain and the real-valued restriction `y ↦ (f y).toReal` is
differentiable there. -/
#check (_root_.is_differentiable_at : (E → EReal) → E → Prop)

#check (_root_.is_differentiable_at_iff_exists_hasFDerivAt :
  ∀ {f : E → EReal} {x : E},
    is_differentiable_at f x ↔
      ∃ g : StrongDual ℝ E,
        x ∈ interior (finite_domain f) ∧
          HasFDerivAt (fun y ↦ (f y).toReal) g x)

end
