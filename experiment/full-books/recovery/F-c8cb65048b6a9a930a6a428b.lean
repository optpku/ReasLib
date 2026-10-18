import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c8cb65048b6a9a930a6a428b







-- Declarations for this item will be appended below by the statement pipeline.

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Lemma 3.2 is a `source-facing` consequence in the chapter directional-derivative API. The owner
objects are the Chapter 3 directional-derivative declarations
`has_directional_derivative_at`/`directional_derivative` together with the Chapter 2 owners
`effective_domain`, `finite_domain`, and `is_convex_function`. Unlike Theorem 3.11, this lemma
does not assume an inner-product or finite-dimensional structure, so its main statement should
remain a direct affine lower bound rather than being collapsed into a subdifferential-max formula.
The reusable owner-side qualification in Chapter 3 is `x ∈ interior (finite_domain f)`; the
textbook `h_ne_bot` plus `x ∈ interior (effective_domain f)` formulation is kept below as a thin
source-facing bridge. -/
-- Semantic recall check: mathlib has related one-variable convex derivative lemmas such as
-- `bddBelow_slope_lt_of_mem_interior`, but this item is a project-specific extended-real
-- directional-derivative statement, so the chapter API remains the correct owner surface here.
recall effective_domain
recall finite_domain
recall is_convex_function
recall directional_derivative

-- Proof sketch: for `y ∈ effective_domain f`, restrict `f` to the segment from `x` to `y`.
-- Convexity gives
-- `(f (x + t • (y - x)) - f x) / t ≤ f y - f x` for every `t ∈ (0, 1)`. Since `x` is an interior
-- point of `finite_domain f`, the right-hand limit of these
-- difference quotients is the directional derivative at `x` along `y - x`, and passing to the
-- limit yields the claimed affine lower bound.
/-  Helper for Lemma 3.2: if a convex extended-real-valued function is finite at one interior
point of its finite domain, then it never takes the value `⊥`. -/

lemma recovered_0
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    ∀ y : E, f y ≠ ⊥ := by
  first
  | exact _root_.valueNeBotOfMemInteriorFiniteDomain
  | exact _root_.valueNeBotOfMemInteriorFiniteDomain (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.valueNeBotOfMemInteriorFiniteDomain <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : E → EReal) (x d : E) (hx : x ∈ interior (finite_domain f))
    {ℓ : ℝ}
    (hd : HasDerivWithinAt (fun t : ℝ ↦ (f (x + t • d)).toReal) ℓ (Set.Ioi 0) 0) :
    has_directional_derivative_at f x d (ℓ : EReal) := by
  first
  | exact _root_.hasDirectionalDerivativeAtOfHasDerivWithinAtIoi
  | exact _root_.hasDirectionalDerivativeAtOfHasDerivWithinAtIoi (f := f) (x := x) (d := d) (hx := hx) (ℓ := ℓ) (hd := hd)
  | solve | apply _root_.hasDirectionalDerivativeAtOfHasDerivWithinAtIoi <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (x y : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) (hy : y ∈ effective_domain f) :
    f y ≥ f x + directional_derivative f x (y - x) := by
  first
  | exact _root_.value_ge_value_add_directional_derivative_at_interior_finite_domain
  | exact _root_.value_ge_value_add_directional_derivative_at_interior_finite_domain (f := f) (x := x) (y := y) (hconvex := hconvex) (hx := hx) (hy := hy)
  | solve | apply _root_.value_ge_value_add_directional_derivative_at_interior_finite_domain <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (x y : E) (hconvex : is_convex_function f)
    (h_ne_bot : ∀ z, f z ≠ ⊥) (hx : x ∈ interior (effective_domain f))
    (hy : y ∈ effective_domain f) :
    f y ≥ f x + directional_derivative f x (y - x) := by
  first
  | exact _root_.value_ge_value_add_directional_derivative_of_mem_effective_domain
  | exact _root_.value_ge_value_add_directional_derivative_of_mem_effective_domain (f := f) (x := x) (y := y) (hconvex := hconvex) (h_ne_bot := h_ne_bot) (hx := hx) (hy := hy)
  | solve | apply _root_.value_ge_value_add_directional_derivative_of_mem_effective_domain <;> assumption

#print axioms recovered_3
end



end Recovery_F_c8cb65048b6a9a930a6a428b
