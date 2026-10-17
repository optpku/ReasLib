import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bd508ed760240aa05f1bf6b2




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-  Helper for Lemma 2.6: an inner-product upper bound on every `b ∈ B` yields the corresponding
upper bound on the primal support function `σ[B]`. -/

lemma recovered_0 (B : Set E) (u p : E)
    (hsep : ∀ b ∈ B, inner ℝ u (b - p) ≤ 0) :
    σ[B] u ≤ (inner ℝ u p : EReal) := by
  first
  | exact _root_.supportFunctionPrimal_le_of_inner_sub_nonpos
  | exact _root_.supportFunctionPrimal_le_of_inner_sub_nonpos (B := B) (u := u) (p := p) (hsep := hsep)
  | solve | apply _root_.supportFunctionPrimal_le_of_inner_sub_nonpos <;> assumption

#print axioms recovered_0

lemma recovered_1 (A B : Set E) {x : E} (hxA : x ∈ A)
    (hxB : x ∉ B) (hB_nonempty : B.Nonempty) (hB_closed : IsClosed B) (hB_convex : Convex ℝ B) :
    ∃ u, σ[B] u < σ[A] u := by
  first
  | exact _root_.existsSupportFunctionGapOfMemNotMemClosedConvex
  | exact _root_.existsSupportFunctionGapOfMemNotMemClosedConvex (A := A) (B := B) (x := x) (hxA := hxA) (hxB := hxB) (hB_nonempty := hB_nonempty) (hB_closed := hB_closed) (hB_convex := hB_convex)
  | solve | apply _root_.existsSupportFunctionGapOfMemNotMemClosedConvex <;> assumption

#print axioms recovered_1

lemma recovered_2
    (A B : Set E) (hB_closed : IsClosed B) (hB_convex : Convex ℝ B) (hσ : σ[A] = σ[B]) :
    A ⊆ B := by
  first
  | exact _root_.subset_of_support_function_eq_of_closed_convex_right
  | exact _root_.subset_of_support_function_eq_of_closed_convex_right (A := A) (B := B) (hB_closed := hB_closed) (hB_convex := hB_convex) (hσ := hσ)
  | solve | apply _root_.subset_of_support_function_eq_of_closed_convex_right <;> assumption

#print axioms recovered_2

theorem recovered_3
    (A B : Set E) (hA_closed : IsClosed A) (hA_convex : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_convex : Convex ℝ B) :
    A = B ↔ σ[A] = σ[B] := by
  first
  | exact _root_.eq_iff_support_function_eq_of_closed_convex
  | exact _root_.eq_iff_support_function_eq_of_closed_convex (A := A) (B := B) (hA_closed := hA_closed) (hA_convex := hA_convex) (hB_closed := hB_closed) (hB_convex := hB_convex)
  | solve | apply _root_.eq_iff_support_function_eq_of_closed_convex <;> assumption

#print axioms recovered_3

theorem recovered_4
    (A B : Set E) (hA_closed : IsClosed A) (hA_convex : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_convex : Convex ℝ B)
    (hσ : σ[A] = σ[B]) :
    A = B := by
  first
  | exact _root_.eq_of_support_function_eq_of_closed_convex
  | exact _root_.eq_of_support_function_eq_of_closed_convex (A := A) (B := B) (hA_closed := hA_closed) (hA_convex := hA_convex) (hB_closed := hB_closed) (hB_convex := hB_convex) (hσ := hσ)
  | solve | apply _root_.eq_of_support_function_eq_of_closed_convex <;> assumption

#print axioms recovered_4
end



end Recovery_F_bd508ed760240aa05f1bf6b2
