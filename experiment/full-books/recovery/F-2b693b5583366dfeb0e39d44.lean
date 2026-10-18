import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_41
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2b693b5583366dfeb0e39d44




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Theorem 6.41 is `source-facing`: the textbook object is the projection point of a convex set,
and the chapter's canonical owner for that object is the set-valued projection mapping `P[C]`
used throughout Chapter 6. Domain sampling for this item uses the local owner
`projection_mapping`, the companion membership lemma `mem_projection_mapping_iff`, the first-order
criterion `norm_eq_iInf_iff_real_inner_le_zero` from mathlib's Hilbert projection API, and the
owner-level convex uniqueness theorem `projection_mapping_subsingleton` from Theorem 6.24. These
show that the primitive data are only the convex set `C`, the base point `x`, and the candidate
projection point `u ∈ C`; closure, nonemptiness, and finite-dimensional completeness are not part
of the core variational statement. The owner-level derived API here is the variational
characterization of membership in `P[C] x`; the textbook singleton identity `P[C] x = {u}` is then
a thin source-facing wrapper over that characterization together with the owner uniqueness theorem,
rather than a new point-valued projection wrapper. -/

/-  Helper for Theorem 6.41: for a convex set `C`, a point `u ∈ C` belongs to the projection set
`P[C] x` exactly when it satisfies the Hilbert-space variational inequality against every point of
`C`. -/

theorem recovered_0
    (C : Set E) (hC_convex : Convex ℝ C) (x : E) {u : E} (hu : u ∈ C) :
    u ∈ P[C] x ↔ ∀ y ∈ C, inner ℝ (x - u) (y - u) ≤ 0 := by
  first
  | exact _root_.mem_projection_mapping_iff_inner_le_zero
  | exact _root_.mem_projection_mapping_iff_inner_le_zero (C := C) (hC_convex := hC_convex) (x := x) (u := u) (hu := hu)
  | solve | apply _root_.mem_projection_mapping_iff_inner_le_zero <;> assumption

#print axioms recovered_0

theorem recovered_1
    (C : Set E) (hC_convex : Convex ℝ C) (x : E) {u : E} (hu : u ∈ C) :
    P[C] x = {u} ↔ ∀ y ∈ C, inner ℝ (x - u) (y - u) ≤ 0 := by
  first
  | exact _root_.projection_mapping_eq_singleton_iff_inner_le_zero
  | exact _root_.projection_mapping_eq_singleton_iff_inner_le_zero (C := C) (hC_convex := hC_convex) (x := x) (u := u) (hu := hu)
  | solve | apply _root_.projection_mapping_eq_singleton_iff_inner_le_zero <;> assumption

#print axioms recovered_1
end



end Recovery_F_2b693b5583366dfeb0e39d44
