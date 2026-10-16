import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_154368a349fe0e0764012ae2



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Lemma 8.4 is `source-facing` in the chapter's constrained maximization API. The relevant owner
abstractions are mathlib's `ConcaveOn`, `ConvexOn`, and `IsMaxOn`. Since `IsMaxOn` does not encode
feasibility of the maximizer, the only local helper introduced here is the optimal-solution set of
feasible maximizers on a given constraint set. -/

/-  The optimal solution set of maximizing `g` over the feasible region `s`. -/

def recovered_0 (g : E → ℝ) (s : Set E) : Set E :=
  {y | y ∈ s ∧ IsMaxOn g s y}

/-  The feasible region cut out by the single constraint `f1 ≤ 0`. -/

example : @recovered_0 = @_root_.optimalSolutionSet := rfl
#print axioms recovered_0

def recovered_1 (f1 : E → ℝ) : Set E :=
  {y | f1 y ≤ 0}

/-  The feasible region cut out by the two constraints `f1 ≤ 0` and `f2 ≤ 0`. -/

example : @recovered_1 = @_root_.oneConstraintFeasibleRegion := rfl
#print axioms recovered_1

def recovered_2 (f1 f2 : E → ℝ) : Set E :=
  {y | f1 y ≤ 0 ∧ f2 y ≤ 0}

/-  The boundary slice of the `f1 ≤ 0` feasible region where `f2 = 0`. -/

example : @recovered_2 = @_root_.twoConstraintFeasibleRegion := rfl
#print axioms recovered_2

def recovered_3 (f1 f2 : E → ℝ) : Set E :=
  {y | f1 y ≤ 0 ∧ f2 y = 0}

-- Proof sketch: unfold `optimalSolutionSet`; membership is exactly feasibility together with the
-- owner predicate `IsMaxOn` on the same feasible region.
/-  A point belongs to `optimalSolutionSet g s` exactly when it is feasible for `s` and maximizes
`g` on `s`. -/

example : @recovered_3 = @_root_.boundaryConstraintFeasibleRegion := rfl
#print axioms recovered_3

@[simp] theorem recovered_4 {g : E → ℝ} {s : Set E} {y : E} :
    y ∈ optimalSolutionSet g s ↔ y ∈ s ∧ IsMaxOn g s y := by
  first
  | exact _root_.mem_optimalSolutionSet
  | solve | apply _root_.mem_optimalSolutionSet <;> assumption

#print axioms recovered_4

def recovered_5 (g f1 f2 : E → ℝ) (yTilde : E) : Prop :=
  f2 yTilde ≤ 0 ∧ optimalSolutionSet g (twoConstraintFeasibleRegion f1 f2) = {yTilde}

/-  The alternative that the two-constraint optimal set is exactly the boundary-constrained
maximizer set. -/

example : @recovered_5 = @_root_.optimalSolutionSetSingletonCase := rfl
#print axioms recovered_5

def recovered_6 (g f1 f2 : E → ℝ) (yTilde : E) : Prop :=
  0 < f2 yTilde ∧
    optimalSolutionSet g (twoConstraintFeasibleRegion f1 f2) =
      optimalSolutionSet g (boundaryConstraintFeasibleRegion f1 f2)

/-  Helper for Lemma 8.4: a feasible point with `f2 < 0` can be improved by moving along the
segment to the unique one-constraint maximizer until the boundary `f2 = 0` is reached. -/

example : @recovered_6 = @_root_.optimalSolutionSetBoundaryCase := rfl
#print axioms recovered_6

lemma recovered_7
    (g f1 f2 : E → ℝ) (hg_concave : ConcaveOn ℝ Set.univ g)
    (hf1_convex : ConvexOn ℝ Set.univ f1) (hf2_convex : ConvexOn ℝ Set.univ f2)
    (yTilde : E)
    (hyTilde :
      optimalSolutionSet g (oneConstraintFeasibleRegion f1) = {yTilde})
    {y : E} (hy : y ∈ twoConstraintFeasibleRegion f1 f2)
    (hy_f2_lt : f2 y < 0) (hyTilde_f2_pos : 0 < f2 yTilde) :
    ∃ z, z ∈ boundaryConstraintFeasibleRegion f1 f2 ∧ g y < g z := by
  first
  | exact _root_.exists_boundary_point_gt_of_mem_twoConstraint_of_f2_lt_zero
  | solve | apply _root_.exists_boundary_point_gt_of_mem_twoConstraint_of_f2_lt_zero <;> assumption

#print axioms recovered_7

theorem recovered_8
    (g f1 f2 : E → ℝ) (hg_concave : ConcaveOn ℝ Set.univ g)
    (hf1_convex : ConvexOn ℝ Set.univ f1) (hf2_convex : ConvexOn ℝ Set.univ f2)
    (yTilde : E)
    (hyTilde :
      optimalSolutionSet g (oneConstraintFeasibleRegion f1) = {yTilde}) :
    Xor'
      (optimalSolutionSetSingletonCase g f1 f2 yTilde)
      (optimalSolutionSetBoundaryCase g f1 f2 yTilde) := by
  first
  | exact _root_.optimalSolutionSet_xor_singleton_or_boundary
  | solve | apply _root_.optimalSolutionSet_xor_singleton_or_boundary <;> assumption

#print axioms recovered_8
end



end Recovery_F_154368a349fe0e0764012ae2
