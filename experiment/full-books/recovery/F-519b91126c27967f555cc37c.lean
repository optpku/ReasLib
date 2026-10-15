import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_519b91126c27967f555cc37c




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-
Definition 3.7: the book's relative interior is the canonical convex-geometry notion
`intrinsicInterior ℝ`.
-/
recall intrinsicInterior
recall mem_intrinsicInterior

/-
The closed-ball membership criterion below is a `bridge/view` theorem. Its `core/canonical`
owner is mathlib's `mem_intrinsicInterior`, and the theorem merely rewrites that owner statement
into the textbook metric characterization inside the affine span.
-/
/-  A point lies in the intrinsic interior of `s` exactly when it belongs to the affine hull of `s`
and some positive closed ball around it, intersected with that affine hull, is contained in `s`.
This is the textbook closed-ball characterization of relative interior. -/

theorem recovered_0 {s : Set E} {x : E} :
    x ∈ intrinsicInterior ℝ s ↔
      x ∈ affineSpan ℝ s ∧
        ∃ ε > 0, Metric.closedBall x ε ∩ affineSpan ℝ s ⊆ s := by
  first
  | exact _root_.mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset
  | solve | apply _root_.mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset <;> assumption

#print axioms recovered_0
end



end Recovery_F_519b91126c27967f555cc37c
