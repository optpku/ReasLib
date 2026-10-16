import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9155286d5caf9acd29a3dc19



-- Declarations for this item will be appended below by the statement pipeline.

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Definition 8.4 is `source-facing`: the textbook introduces the admissible stepsizes obtained by
minimizing the one-dimensional restriction of `f` along the negative gradient direction at the
current iterate. Domain sampling shows that the `core/canonical` minimizer owner is mathlib's
`IsMinOn` on the feasible ray `Set.Ici 0`, while the chapter already uses the ambient gradient
minimizers of that line-search objective, with no extra argmin wrapper structure. -/

/-  Definition 8.4: the exact line search stepsizes at the current iterate `x` are the
nonnegative scalars that minimize the one-dimensional descent objective
`t ↦ f (x - t • ∇ f x)` over all `t ≥ 0`. -/

def recovered_0 (f : E → ℝ) (x : E) : Set ℝ :=
  {t | t ∈ Set.Ici (0 : ℝ) ∧ IsMinOn (fun s ↦ f (x - s • ∇ f x)) (Set.Ici 0) t}

-- Proof sketch: unfold `exact_line_search_stepsizes`; membership is definitionally the conjunction
-- that `t` is feasible (`t ≥ 0`) and that it minimizes the line-search objective on the feasible
-- ray `Set.Ici 0`.
/-  A scalar belongs to `exact_line_search_stepsizes f x` exactly when it is nonnegative and
minimizes `t ↦ f (x - t • ∇ f x)` over all nonnegative step sizes. -/

example : @recovered_0 = @_root_.exact_line_search_stepsizes := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : E → ℝ} {x : E} {t : ℝ} :
    t ∈ exact_line_search_stepsizes f x ↔
      0 ≤ t ∧ IsMinOn (fun s ↦ f (x - s • ∇ f x)) (Set.Ici 0) t := by
  first
  | exact _root_.mem_exact_line_search_stepsizes_iff
  | solve | apply _root_.mem_exact_line_search_stepsizes_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 (f : E → ℝ) (x : E) :
    exact_line_search_stepsizes f x ⊆ Set.Ici (0 : ℝ) := by
  first
  | exact _root_.exact_line_search_stepsizes_subset_Ici
  | solve | apply _root_.exact_line_search_stepsizes_subset_Ici <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_9155286d5caf9acd29a3dc19
