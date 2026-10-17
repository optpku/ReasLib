import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3be7d31180f47acec6af8292






-- Declarations for this item will be appended below by the statement pipeline.

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 4.3 is `source-facing`: it identifies the conjugate of the support function with
the indicator of the closed convex hull. The owner abstractions already live upstream:
the indicator notation `δ_ C` in Chapter 2, the primal support-function owner `σ[C]`
in Chapter 2, and
Definition 4.1's owner pair `conjugate_function` / `conjugate_function_primal`. This file
therefore keeps only the proposition itself. -/
recall conjugate_function_primal

-- Semantic recall: `lean_leansearch` surfaced only general closed-convex-hull API, not a
-- project-specific owner theorem for this exact conjugacy identity, so this file keeps the
-- faithful source-facing statement directly on the chapter owners `σ[C]` and `f∗`.
-- Proof sketch: combine Proposition 4.1 with the Chapter 2 support-function invariance under
-- convex hull and closure, then use the finite-dimensional Euclidean biconjugation setup from the
-- surrounding Chapter 4 results.
/-  Helper for Proposition 4.3: replacing a set by its closure does not change the primal support
function `σ[C]`. -/

lemma recovered_0 (C : Set E) :
    σ[C] = σ[closure C] := by
  first
  | exact _root_.supportFunctionPrimal_eq_closure
  | exact _root_.supportFunctionPrimal_eq_closure (C := C)
  | solve | apply _root_.supportFunctionPrimal_eq_closure <;> assumption

#print axioms recovered_0

lemma recovered_1 (C : Set E) :
    σ[C] = σ[convexHull ℝ C] := by
  first
  | exact _root_.supportFunctionPrimal_eq_convexHull
  | exact _root_.supportFunctionPrimal_eq_convexHull (C := C)
  | solve | apply _root_.supportFunctionPrimal_eq_convexHull <;> assumption

#print axioms recovered_1

lemma recovered_2 (C : Set E) :
    σ[C] = σ[closure (convexHull ℝ C)] := by
  first
  | exact _root_.supportFunctionPrimal_eq_closureConvexHull
  | exact _root_.supportFunctionPrimal_eq_closureConvexHull (C := C)
  | solve | apply _root_.supportFunctionPrimal_eq_closureConvexHull <;> assumption

#print axioms recovered_2

lemma recovered_3
    (K : Set E) (u : E) (α : ℝ) (hK : ∀ k ∈ K, inner ℝ u k ≤ α) :
    σ[K] u ≤ (α : EReal) := by
  first
  | exact _root_.supportFunctionPrimal_le_of_forall_inner_le
  | exact _root_.supportFunctionPrimal_le_of_forall_inner_le (K := K) (u := u) (α := α) (hK := hK)
  | solve | apply _root_.supportFunctionPrimal_le_of_forall_inner_le <;> assumption

#print axioms recovered_3

lemma recovered_4
    (K : Set E) {y : E} (hy : y ∈ K) :
    (σ[K]∗) y = 0 := by
  first
  | exact _root_.conjugateSupportFunction_eq_zero_of_mem
  | exact _root_.conjugateSupportFunction_eq_zero_of_mem (K := K) (y := y) (hy := hy)
  | solve | apply _root_.conjugateSupportFunction_eq_zero_of_mem <;> assumption

#print axioms recovered_4

lemma recovered_5
    (K : Set E) (hK_closed : IsClosed K) (hK_convex : Convex ℝ K) {y : E} (hy : y ∉ K) :
    (σ[K]∗) y = ⊤ := by
  first
  | exact _root_.conjugateSupportFunction_eq_top_of_not_mem
  | exact _root_.conjugateSupportFunction_eq_top_of_not_mem (K := K) (hK_closed := hK_closed) (hK_convex := hK_convex) (y := y) (hy := hy)
  | solve | apply _root_.conjugateSupportFunction_eq_top_of_not_mem <;> assumption

#print axioms recovered_5

theorem recovered_6
    (C : Set E) :
    (σ[C]∗) = δ_ (closure (convexHull ℝ C)) := by
  first
  | exact _root_.conjugateSupportFunction_eq_extendedIndicator
  | exact _root_.conjugateSupportFunction_eq_extendedIndicator (C := C)
  | solve | apply _root_.conjugateSupportFunction_eq_extendedIndicator <;> assumption

#print axioms recovered_6

@[simp] theorem recovered_7
    (C : Set E) (x : E) :
    (σ[C]∗) x = (δ_ (closure (convexHull ℝ C))) x := by
  first
  | exact _root_.conjugate_function_support_function_apply_eq_extendedIndicator_closure_convexHull
  | exact _root_.conjugate_function_support_function_apply_eq_extendedIndicator_closure_convexHull (C := C) (x := x)
  | solve | apply _root_.conjugate_function_support_function_apply_eq_extendedIndicator_closure_convexHull <;> assumption

#print axioms recovered_7
end



end Recovery_F_3be7d31180f47acec6af8292
