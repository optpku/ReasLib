module

public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
public import ReasLib.Analysis.Convex.Subgradient
public import ReasLib.Analysis.Convex.Subdifferential.Predicate

@[expose] public section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 3.1: a functional `g : Module.Dual ℝ E` is a subgradient of
`f : E → EReal` at `x` when `x` lies in the effective domain of `f` and the
subgradient inequality `f y ≥ f x + g (y - x)` holds for every `y`. -/
#check (_root_.is_subgradient_at : (E → EReal) → E → Module.Dual ℝ E → Prop)

#check (_root_.is_subgradient_at_iff_forall_mem_effective_domain :
  ∀ (f : E → EReal) (x : E) (g : Module.Dual ℝ E),
    is_subgradient_at f x g ↔
      x ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f, f y ≥ f x + (g (y - x) : EReal))

#check (_root_.is_subgradient_at_coe_iff :
  ∀ (f : E → ℝ) (x : E) (g : Module.Dual ℝ E),
    is_subgradient_at (fun y ↦ (f y : EReal)) x g ↔
      ∀ y : E, f y ≥ f x + g (y - x))

end
