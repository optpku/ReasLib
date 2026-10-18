import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c531c68301fc51283830be21




-- Declarations for this item will be appended below by the statement pipeline.

universe u v

open Filter
open InnerProductSpace (toDual)
open scoped Topology RealInnerProductSpace Gradient

noncomputable section

section

variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [Finite ι] [Nonempty ι]

/- Proposition 3.11 is a `bridge/view` item on the chapter owner layer of finite nonempty index
types: the owner max rule is `directional_derivative_iSup_eq_iSup_active_indices`, and the owner
calculus bridges are `has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt` and
`directional_derivative_eq_of_mem_interior_of_hasFDerivAt`, organized around the chapter owner
predicate `is_differentiable_at`. The active-indexed gradient pairing formula is therefore derived
from those owner declarations rather than from a second local `Fin`-specific wrapper or a
proof-artifact `effective_domain`/global-`≠ ⊥` interface. -/
recall finite_domain
recall is_differentiable_at
recall directional_derivative_iSup_eq_iSup_active_indices
recall directional_derivative_eq_of_mem_interior_of_hasFDerivAt

-- Proof sketch: unpack `is_differentiable_at (f i) x` into the owner interior-finite-domain
-- hypothesis and differentiability of `y ↦ (f i y).toReal`. The former gives the local
-- finiteness needed to construct the directional derivative of each summand, and the latter
-- identifies that derivative with the inner product of the gradient against `d`. Applying the
-- finite-family active-index max rule and substituting these values yields the formula.
/-  Proposition 3.11: if each function in a finite family of extended-real-valued functions is
differentiable at `x` in the sense of Definition 3.10, then the directional derivative of the
pointwise maximum is the maximum of the active gradient pairings `⟪∇ f_i(x), d⟫`. -/

theorem recovered_0
    (f : ι → E → EReal) (x d : E) (hdiff : ∀ i : ι, is_differentiable_at (f i) x) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup fun i : {i : ι // f i x = iSup fun j : ι ↦ f j x} ↦
        ((⟪∇ (fun y ↦ (f i y).toReal) x, d⟫ : ℝ) : EReal) := by
  first
  | exact _root_.directional_derivative_pointwise_max_eq_sup'_active_gradient_pairings
  | exact _root_.directional_derivative_pointwise_max_eq_sup'_active_gradient_pairings (f := f) (x := x) (d := d) (hdiff := hdiff)
  | solve | apply _root_.directional_derivative_pointwise_max_eq_sup'_active_gradient_pairings <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_c531c68301fc51283830be21
