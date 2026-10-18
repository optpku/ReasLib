import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_55
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6fde7101647c13fa1ef72cd6








-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E]

/- Theorem 6.55 spans the view, core, and source-facing layers of the Moreau-envelope API.

- Part (1) is `bridge/view` only: Definition 6.7 already owns the identity `M[μ, f] = f □ ω(μ)`,
  so this file reuses that owner directly instead of introducing a duplicate theorem wrapper.
- `moreau_envelope_is_convex_of_convex` is `core/canonical`: convexity belongs to the chapter
  owner predicate `is_convex_function`.
- `moreau_envelope_eq_real_of_proper_convex` and
  `moreau_envelope_toReal_convexOn_of_proper_convex` are `source-facing` consequences
  showing that, when `f` is proper, closed, and convex and `μ > 0`, the owner is finite
  everywhere and therefore yields a real-valued convex function on the whole space.

The convexity owner statement itself only needs convexity, while the source-facing real-valued
consequences keep the textbook proper/closed/convex hypotheses. -/

/- Theorem 6.55: Definition 6.7 already states the textbook identity
`M[μ, f] = f □ ω(μ)`, so the canonical owner is reused directly here. -/
recall moreau_envelope

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-  Helper for Theorem 6.55: a proper closed convex extended-real-valued function admits a global
affine minorant. -/

lemma recovered_0
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    ∃ l : E →L[ℝ] ℝ, ∃ c : ℝ, ∀ y, ((l y + c : ℝ) : EReal) ≤ f y := by
  first
  | exact _root_.exists_affine_minorant_of_proper_closed_convex
  | exact _root_.exists_affine_minorant_of_proper_closed_convex (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.exists_affine_minorant_of_proper_closed_convex <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : E → EReal) (μ : PosReal) (x : E) (l : E →L[ℝ] ℝ) (c : ℝ)
    (hminor : ∀ y, ((l y + c : ℝ) : EReal) ≤ f y) :
    ∃ B : ℝ, ∀ y,
      (B : EReal) ≤ f y + ((((1 / (2 * μ) : ℝ) * ‖x - y‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.moreau_penalized_objective_bounded_below
  | exact _root_.moreau_penalized_objective_bounded_below (f := f) (μ := μ) (x := x) (l := l) (c := c) (hminor := hminor)
  | solve | apply _root_.moreau_penalized_objective_bounded_below <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f : E → EReal) (μ : PosReal) (hf_proper : IsProperExtendedRealFunction f) (x : E) :
    M[μ, f] x ≠ ⊤ := by
  first
  | exact _root_.moreau_envelope_ne_top_of_proper
  | exact _root_.moreau_envelope_ne_top_of_proper (f := f) (μ := μ) (hf_proper := hf_proper) (x := x)
  | solve | apply _root_.moreau_envelope_ne_top_of_proper <;> assumption

#print axioms recovered_2

lemma recovered_3
    (f : E → EReal) (μ : PosReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    M[μ, f] x ≠ ⊥ := by
  first
  | exact _root_.moreau_envelope_ne_bot_of_proper_closed_convex
  | exact _root_.moreau_envelope_ne_bot_of_proper_closed_convex (f := f) (μ := μ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.moreau_envelope_ne_bot_of_proper_closed_convex <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : E → EReal) (μ : PosReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) (x : E) :
    ∃ r : ℝ, M[μ, f] x = (r : EReal) := by
  first
  | exact _root_.moreau_envelope_eq_real_of_proper_convex
  | exact _root_.moreau_envelope_eq_real_of_proper_convex (f := f) (μ := μ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.moreau_envelope_eq_real_of_proper_convex <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (μ : PosReal) (hf_convex : is_convex_function f) :
    is_convex_function (M[μ, f]) := by
  first
  | exact _root_.moreau_envelope_is_convex_of_convex
  | exact _root_.moreau_envelope_is_convex_of_convex (f := f) (μ := μ) (hf_convex := hf_convex)
  | solve | apply _root_.moreau_envelope_is_convex_of_convex <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → EReal) (μ : PosReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) :
    ConvexOn ℝ Set.univ (fun x ↦ (M[μ, f] x).toReal) := by
  first
  | exact _root_.moreau_envelope_toReal_convexOn_of_proper_convex
  | exact _root_.moreau_envelope_toReal_convexOn_of_proper_convex (f := f) (μ := μ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.moreau_envelope_toReal_convexOn_of_proper_convex <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_6fde7101647c13fa1ef72cd6
