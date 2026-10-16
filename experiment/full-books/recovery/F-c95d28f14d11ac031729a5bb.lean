import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_16
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c95d28f14d11ac031729a5bb



-- Declarations for this item will be appended below by the statement pipeline.

universe u v w

open scoped BigOperators

section

variable {ι : Type w} [Fintype ι] {E : Type u} {α : Type v} [AddCommMonoid α]

/- Definition 8.16 is `source-facing`: the textbook introduces the constrained finite-sum model
`min {∑ᵢ fᵢ(x) : x ∈ C}` used by the incremental projected subgradient method. The genuinely new
mathematical object here is the aggregate objective `x ↦ ∑ i, f i x`, while the optimization
viewpoint is canonically expressed in mathlib through `IsMinOn` for the chosen feasible set `C`.
The public owner is therefore the aggregate objective, with a companion bridge to the minimization
predicate. -/

/-  Definition 8.16: the incremental projected subgradient problem uses the aggregate objective
obtained by summing the component functions `f i`. -/

def recovered_0 (f : ι → E → α) : E → α :=
  fun x ↦ ∑ i, f i x

-- Proof sketch: unfold `finite_sum_objective`; evaluation at `x` is definitionally the finite sum
-- of the component objective values `f i x`.
/-  Evaluating the finite-sum objective at `x` gives the sum of the component values `f i x`. -/

example : @recovered_0 = @_root_.finite_sum_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (f : ι → E → α) (x : E) :
    finite_sum_objective f x = ∑ i, f i x := by
  first
  | exact _root_.finite_sum_objective_apply
  | solve | apply _root_.finite_sum_objective_apply <;> assumption

#print axioms recovered_1
end

section

variable {ι : Type w} [Fintype ι] {E : Type u} {α : Type v} [AddCommMonoid α] [Preorder α]

-- Proof sketch: unfold `finite_sum_objective`; this turns the displayed `IsMinOn` statement into
-- the same minimization predicate for the explicit pointwise sum `fun y ↦ ∑ i, f i y`.
/-  Minimizing the finite-sum objective on `C` is exactly minimizing the explicit sum
`x ↦ ∑ i, f i x` on `C`. -/

theorem recovered_2
    {f : ι → E → α} {C : Set E} {x : E} :
    IsMinOn (finite_sum_objective f) C x ↔
      IsMinOn (fun y ↦ ∑ i, f i y) C x := by
  first
  | exact _root_.isMinOn_finite_sum_objective_iff
  | solve | apply _root_.isMinOn_finite_sum_objective_iff <;> assumption

#print axioms recovered_2
end



end Recovery_F_c95d28f14d11ac031729a5bb
