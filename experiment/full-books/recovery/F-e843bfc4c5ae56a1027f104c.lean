import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e843bfc4c5ae56a1027f104c




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Theorem 5.17 is a `bridge/view` item: it compares the source-facing strong-convexity owner
`is_strongly_convex_function` from Definition 5.16 with the source-facing convexity owner
`is_convex_function` from Chapter 2 after subtracting the quadratic correction
`x ↦ (σ / 2) ‖x‖²`. The Euclidean-space hypothesis is formalized by `InnerProductSpace ℝ E`,
which is exactly the structure needed for mathlib's canonical characterization
`strongConvexOn_iff_convex`. -/

-- Semantic recall: mathlib provides the real-valued owner theorem
-- `strongConvexOn_iff_convex`; this item keeps the chapter's extended-real-valued API as the
-- main statement by using the canonical owners from Chapter 2 and `Definition_5_16`.

/-  Bridge/view companion to Theorem 5.17: after passing to the real-valued restriction on
`effective_domain f`, source strong convexity is exactly convexity of the quadratic shift in
mathlib's canonical `ConvexOn` form. -/

theorem recovered_0
    (f : E → EReal) (σ : ℝ) (hσ : 0 < σ) (h_ne_bot : ∀ x, f x ≠ ⊥) :
    is_strongly_convex_function f σ ↔
      ConvexOn ℝ (effective_domain f)
        (fun x ↦ (f x).toReal - (σ / 2) * ‖x‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.is_strongly_convex_function_iff_convexOn_toReal_sub_half_sigma_norm_sq
  | exact _root_.is_strongly_convex_function_iff_convexOn_toReal_sub_half_sigma_norm_sq (f := f) (σ := σ) (hσ := hσ) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.is_strongly_convex_function_iff_convexOn_toReal_sub_half_sigma_norm_sq <;> assumption

#print axioms recovered_0

lemma recovered_1 {a : EReal} {r : ℝ} (ha : a ≠ ⊥) :
    a - (r : EReal) ≠ ⊥ := by
  first
  | exact _root_.sub_coe_neBot_of_neBot
  | exact _root_.sub_coe_neBot_of_neBot (a := a) (r := r) (ha := ha)
  | solve | apply _root_.sub_coe_neBot_of_neBot <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f : E → EReal) (q : E → ℝ) (h_ne_bot : ∀ x, f x ≠ ⊥) :
    effective_domain (fun x ↦ f x - ((q x : ℝ) : EReal)) = effective_domain f := by
  first
  | exact _root_.effective_domain_sub_coe_eq
  | exact _root_.effective_domain_sub_coe_eq (f := f) (q := q) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.effective_domain_sub_coe_eq <;> assumption

#print axioms recovered_2

lemma recovered_3
    (f : E → EReal) (q : E → ℝ) (h_ne_bot : ∀ x, f x ≠ ⊥)
    {x : E} (hx : x ∈ effective_domain f) :
    (f x - ((q x : ℝ) : EReal)).toReal = (f x).toReal - q x := by
  first
  | exact _root_.toReal_sub_coe_eq
  | exact _root_.toReal_sub_coe_eq (f := f) (q := q) (h_ne_bot := h_ne_bot) (x := x) (hx := hx)
  | solve | apply _root_.toReal_sub_coe_eq <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : E → EReal) (σ : ℝ) (hσ : 0 < σ) (h_ne_bot : ∀ x, f x ≠ ⊥) :
    is_strongly_convex_function f σ ↔
      is_convex_function
        (fun x ↦ f x - ((((σ / 2) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
  first
  | exact _root_.is_strongly_convex_function_iff_sub_half_sigma_norm_sq_is_convex
  | exact _root_.is_strongly_convex_function_iff_sub_half_sigma_norm_sq_is_convex (f := f) (σ := σ) (hσ := hσ) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.is_strongly_convex_function_iff_sub_half_sigma_norm_sq_is_convex <;> assumption

#print axioms recovered_4
end



end Recovery_F_e843bfc4c5ae56a1027f104c
