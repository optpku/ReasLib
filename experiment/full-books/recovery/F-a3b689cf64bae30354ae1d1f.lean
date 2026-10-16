import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_24
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a3b689cf64bae30354ae1d1f





-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/- Theorem 6.24 is `bridge/view`: it identifies the proximal mapping of the indicator `δ_C` with
the source-facing set-valued projection map onto `C`. The owner abstractions already in the
project are Chapter 2's `extendedIndicator` and Chapter 6's `prox[f]`. Proposition 3.12's
single-valued `metricProjection` is intentionally not the core owner here, because Theorem 6.24
assumes only that `C` is nonempty and therefore works at the general minimizer-set level rather
than under closed-convex hypotheses. -/

/-  The set-valued projection mapping `P_C` sends `x` to the points of `C` minimizing
`y ↦ ‖y - x‖` over `C`. -/

def recovered_0 (C : Set E) : E → Set E :=
  fun x ↦ {y | y ∈ C ∧ IsMinOn (fun z ↦ ‖z - x‖) C y}


example : @recovered_0 = @_root_.projection_mapping := rfl
#print axioms recovered_0

-- Proof sketch: unfold `projection_mapping`; membership in `P[C] x` is definitionally the
-- conjunction that `y ∈ C` and that `y` minimizes the distance from `x` over `C`.
/-  A point `y` belongs to `P[C] x` exactly when `y ∈ C` and it minimizes the distance from `x`
over `C`. -/
@[simp]

theorem recovered_1 {C : Set E} {x y : E} :
    y ∈ P[C] x ↔ y ∈ C ∧ IsMinOn (fun z ↦ ‖z - x‖) C y := by
  first
  | exact _root_.mem_projection_mapping_iff
  | exact _root_.mem_projection_mapping_iff (C := C) (x := x) (y := y)
  | solve | apply _root_.mem_projection_mapping_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 {C : Set E} {x y : E} (hy : y ∈ P[C] x) :
    y ∈ C := by
  first
  | exact _root_.mem_of_mem_projection_mapping
  | exact _root_.mem_of_mem_projection_mapping (C := C) (x := x) (y := y) (hy := hy)
  | solve | apply _root_.mem_of_mem_projection_mapping <;> assumption

#print axioms recovered_2

theorem recovered_3 {C : Set E} {x y : E} (hy : y ∈ P[C] x) :
    ‖x - y‖ = ⨅ z : C, ‖x - z‖ := by
  first
  | exact _root_.norm_eq_iInf_of_mem_projection_mapping
  | exact _root_.norm_eq_iInf_of_mem_projection_mapping (C := C) (x := x) (y := y) (hy := hy)
  | solve | apply _root_.norm_eq_iInf_of_mem_projection_mapping <;> assumption

#print axioms recovered_3

theorem recovered_4
    (C D : Set E) (x : E)
    (hproj_nonempty : (P[C] x).Nonempty)
    (hproj_subset : P[C] x ⊆ D) :
    P[D ∩ C] x = P[C] x := by
  first
  | exact _root_.projection_mapping_inter_eq_of_projection_mapping_subset
  | exact _root_.projection_mapping_inter_eq_of_projection_mapping_subset (C := C) (D := D) (x := x) (hproj_nonempty := hproj_nonempty) (hproj_subset := hproj_subset)
  | solve | apply _root_.projection_mapping_inter_eq_of_projection_mapping_subset <;> assumption

#print axioms recovered_4

theorem recovered_5 [ProperSpace E]
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (x : E) :
    (P[C] x).Nonempty := by
  first
  | exact _root_.projection_mapping_nonempty_of_nonempty_isClosed
  | exact _root_.projection_mapping_nonempty_of_nonempty_isClosed (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (x := x)
  | solve | apply _root_.projection_mapping_nonempty_of_nonempty_isClosed <;> assumption

#print axioms recovered_5
section InnerProduct

variable [InnerProductSpace ℝ E]

-- Proof sketch: two points of `P[C] x` both realize the same infimum distance. The Hilbert-space
-- characterization `norm_eq_iInf_iff_real_inner_le_zero` turns each minimizing property into a
-- variational inequality. Evaluating these inequalities against the other point and combining them
-- forces the squared distance between the two points to be nonpositive, hence zero.
/-  For a convex set `C`, any two points in the projection set `P[C] x` coincide. -/

theorem recovered_6 {C : Set E} (hC_convex : Convex ℝ C) {x u v : E}
    (hu : u ∈ P[C] x) (hv : v ∈ P[C] x) : u = v := by
  first
  | exact _root_.eq_of_mem_projection_mapping
  | exact _root_.eq_of_mem_projection_mapping (C := C) (hC_convex := hC_convex) (x := x) (u := u) (v := v) (hu := hu) (hv := hv)
  | solve | apply _root_.eq_of_mem_projection_mapping <;> assumption

#print axioms recovered_6

theorem recovered_7
    (C : Set E) (hC_convex : Convex ℝ C) (x : E) :
    (P[C] x).Subsingleton := by
  first
  | exact _root_.projection_mapping_subsingleton
  | exact _root_.projection_mapping_subsingleton (C := C) (hC_convex := hC_convex) (x := x)
  | solve | apply _root_.projection_mapping_subsingleton <;> assumption

#print axioms recovered_7
end InnerProduct

-- Proof sketch: unfold `prox[extendedIndicator C] x` and `extendedIndicator`. On `C`, the
-- proximal objective reduces to `(1 / 2) ‖y - x‖^2`, while outside `C` it is `⊤`, so its
-- minimizers are exactly the minimizers of `y ↦ ‖y - x‖^2` on `C`. Because `t ↦ t^2` is strictly
-- increasing on `[0, ∞)`, these are the same as the minimizers of `y ↦ ‖y - x‖` on `C`, namely
-- the points of `P[C] x`.
/-  Theorem 6.24: for a nonempty set `C`, the proximal mapping of the indicator function `δ_C`
coincides with the set-valued projection mapping `P_C`. -/

theorem recovered_8 (C : Set E) (hC : C.Nonempty) (x : E) :
    prox[extendedIndicator C] x = P[C] x := by
  first
  | exact _root_.prox_extendedIndicator_eq_projection_mapping
  | exact _root_.prox_extendedIndicator_eq_projection_mapping (C := C) (hC := hC) (x := x)
  | solve | apply _root_.prox_extendedIndicator_eq_projection_mapping <;> assumption

#print axioms recovered_8
end



end Recovery_F_a3b689cf64bae30354ae1d1f
