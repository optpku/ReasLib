import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_58b1c640f886e53ffb07159c







-- Declarations for this item will be appended below by the statement pipeline.

universe u

open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E → EReal) (x d : E)

/- This file uses the source-facing owner `has_directional_derivative_at` from Definition 3.8.
The canonical totalized owner `directional_derivative` already comes with the bridge
`directional_derivative_eq_of_has_directional_derivative_at`, so the public entry remains an
existence statement rather than a parallel owner-level wrapper theorem. Within Chapter 3, the
reusable owner-level companion is the finite-domain interior formulation; the textbook
proper/effective-domain statement is a thin bridge obtained from
`finite_domain_eq_effective_domain`. -/
recall is_convex_function
recall has_directional_derivative_at
recall finite_domain
recall effective_domain

-- Proof sketch: restrict `f` to the affine line `t ↦ x + t • d`, obtaining a convex
-- extended-real-valued function on `ℝ`. Since `x` lies in the interior of `finite_domain f`,
-- this one-dimensional restriction is finite on some interval around `0`, so its secant slopes on
-- `(0, r]` are monotone and bounded. Their right limit at `0` therefore exists and is finite,
-- giving the desired directional derivative.
/-  Helper theorem: the stronger finite-domain interior hypothesis also yields a finite directional
derivative witness. -/

theorem recovered_0
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    ∃ ℓ : ℝ, has_directional_derivative_at f x d ℓ := by
  first
  | exact _root_.exists_real_has_directional_derivative_at_of_convex_interior_point
  | exact _root_.exists_real_has_directional_derivative_at_of_convex_interior_point (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.exists_real_has_directional_derivative_at_of_convex_interior_point <;> assumption

#print axioms recovered_0

theorem recovered_1
    [IsProperExtendedRealFunction f] (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    ∃ ℓ : ℝ, has_directional_derivative_at f x d ℓ := by
  first
  | exact _root_.exists_real_has_directional_derivative_at_of_proper_convex
  | exact _root_.exists_real_has_directional_derivative_at_of_proper_convex (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.exists_real_has_directional_derivative_at_of_proper_convex <;> assumption

#print axioms recovered_1
end



end Recovery_F_58b1c640f886e53ffb07159c
