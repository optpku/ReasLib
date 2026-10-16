import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_666348178cc1b4721bbc7a85



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {E : Type u} {α : Type v} [LinearOrder α]

/- Definition 8.8 is `source-facing`: the textbook introduces the running minimum of the attained
objective values along a given iterate sequence `x^0, x^1, ...`. In this domain the canonical
finite-minimum owner is mathlib's `Finset.min'` applied to the image of the prefix
`Finset.range (k + 1)`, so the public API records the best value achieved up to iteration `k`
directly as that finite minimum, without introducing a surrogate wrapper for the iterate history. -/

-- Proof sketch: the prefix index set `Finset.range (k + 1)` contains `0`, hence its image under
-- `n ↦ f (x n)` contains the initial objective value `f (x 0)`.
/-  The finite set of objective values attained up to iteration `k` is nonempty. -/

theorem recovered_0 (f : E → α) (x : ℕ → E) (k : ℕ) :
    ((Finset.range (k + 1)).image fun n ↦ f (x n)).Nonempty := by
  first
  | exact _root_.objective_value_prefix_nonempty
  | solve | apply _root_.objective_value_prefix_nonempty <;> assumption

#print axioms recovered_0

def recovered_1 (f : E → α) (x : ℕ → E) (k : ℕ) : α :=
  ((Finset.range (k + 1)).image fun n ↦ f (x n)).min' (objective_value_prefix_nonempty f x k)

/-  Helper for Definition 8.8: each prefix objective value belongs to the image finset of all
objective values attained up to iteration `k`. -/

example : @recovered_1 = @_root_.best_achieved_function_value := rfl
#print axioms recovered_1

lemma recovered_2
    (f : E → α) (x : ℕ → E) {k n : ℕ} (hn : n ∈ Finset.range (k + 1)) :
    f (x n) ∈ ((Finset.range (k + 1)).image fun m ↦ f (x m)) := by
  first
  | exact _root_.objective_value_mem_prefix_image
  | solve | apply _root_.objective_value_mem_prefix_image <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → α) (x : ℕ → E) (k n : ℕ) (hn : n ∈ Finset.range (k + 1)) :
    best_achieved_function_value f x k ≤ f (x n) := by
  first
  | exact _root_.best_achieved_function_value_le_objective_value
  | solve | apply _root_.best_achieved_function_value_le_objective_value <;> assumption

#print axioms recovered_3
end



end Recovery_F_666348178cc1b4721bbc7a85
