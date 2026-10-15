import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_94e7953e205577e038059bd6



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Theorem 3.2 is `source-facing` in finite-dimensional convex geometry. Its owner abstractions are
Mathlib's separation theorem `geometric_hahn_banach_of_nonempty_interior_point`, together with the
finite-dimensional affine-span and dual-annihilator API. The primitive data are only the convex set
`C` and the comparison point `y`; the supporting functional is derived from those owner
constructions rather than stored through any local wrapper. -/

-- Proof sketch: if `interior C` is nonempty, apply
-- `geometric_hahn_banach_of_nonempty_interior_point` directly. If `interior C = ∅`, then
-- `affineSpan ℝ C` is proper. When `y ∉ affineSpan ℝ C`, strictly separate `y` from that closed
-- affine subspace. When `y ∈ affineSpan ℝ C`, choose a nonzero functional in the dual
-- annihilator of the direction of `affineSpan ℝ C`; it is constant on the affine span, hence on
-- `C`, so its value on `C` equals its value at `y`.
/-  Theorem 3.2: supporting hyperplane theorem. A nonempty convex set and a point outside its
interior admit a nonzero continuous linear functional whose value on the set is bounded above by
its value at the point. -/

theorem recovered_0 {C : Set E} {y : E} (hC_nonempty : C.Nonempty)
    (hC_convex : Convex ℝ C) (hy : y ∉ interior C) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∀ x ∈ C, p x ≤ p y := by
  first
  | exact _root_.supporting_hyperplane_of_not_mem_interior
  | solve | apply _root_.supporting_hyperplane_of_not_mem_interior <;> assumption

#print axioms recovered_0
end



end Recovery_F_94e7953e205577e038059bd6
