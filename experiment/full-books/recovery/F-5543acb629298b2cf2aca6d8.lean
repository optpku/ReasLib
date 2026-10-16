import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5543acb629298b2cf2aca6d8



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 3.1 is the `source-facing` primitive predicate for Chapter 3 subdifferential
theory. The owner set-valued abstraction appears next as `subdifferential`; any finite-valued or
topologized forms should remain derived bridge/view API rather than parallel primitive data. -/

/-  Definition 3.1: a vector `g ∈ E* = Module.Dual ℝ E` is a subgradient of
`f : E → EReal` at `x` when `x` lies in the effective domain of `f` and the
subgradient inequality `f y ≥ f x + g (y - x)` holds for every `y`. -/

def recovered_0 (f : E → EReal) (x : E) (g : Module.Dual ℝ E) : Prop :=
  x ∈ effective_domain f ∧ ∀ y : E, f y ≥ f x + (g (y - x) : EReal)

-- Proof sketch: one implication is immediate by restriction. For the converse, if `y` is outside
-- the effective domain then `¬ f y < ⊤`, hence `⊤ ≤ f y`; together with `f y ≤ ⊤` this gives
-- `f y = ⊤`, so the inequality is automatic there.
/-  The subgradient inequality may be checked only on the effective domain, since outside that set
`f y = ⊤` and the inequality is automatic. -/

example : @recovered_0 = @_root_.is_subgradient_at := rfl
#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (x : E) (g : Module.Dual ℝ E) :
    is_subgradient_at f x g ↔
      x ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f, f y ≥ f x + (g (y - x) : EReal) := by
  first
  | exact _root_.is_subgradient_at_iff_forall_mem_effective_domain
  | exact _root_.is_subgradient_at_iff_forall_mem_effective_domain (f := f) (x := x) (g := g)
  | solve | apply _root_.is_subgradient_at_iff_forall_mem_effective_domain <;> assumption

#print axioms recovered_1

theorem recovered_2 (f : E → ℝ) (x : E) (g : Module.Dual ℝ E) :
    is_subgradient_at (fun y ↦ (f y : EReal)) x g ↔ ∀ y : E, f y ≥ f x + g (y - x) := by
  first
  | exact _root_.is_subgradient_at_coe_iff
  | exact _root_.is_subgradient_at_coe_iff (f := f) (x := x) (g := g)
  | solve | apply _root_.is_subgradient_at_coe_iff <;> assumption

#print axioms recovered_2
end



end Recovery_F_5543acb629298b2cf2aca6d8
