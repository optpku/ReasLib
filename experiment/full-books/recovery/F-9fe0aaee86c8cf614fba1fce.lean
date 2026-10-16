import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9fe0aaee86c8cf614fba1fce




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/- Definition 7.1 is `source-facing`: it records invariance of a proper extended-real-valued
function under a chosen family of orthogonal symmetries of `ℝ^ι`. The `core/canonical` owner for
those symmetries in mathlib and this project is `Matrix.orthogonalGroup ι ℝ`, and the action on
`ι → ℝ` is the inherited matrix action. Primitive data are therefore just properness together with
invariance under every matrix in the chosen family. -/

/-  Definition 7.1: a proper extended-real-valued function on `ι → ℝ` is symmetric with respect to
a family `𝒜` of orthogonal matrices if it is invariant under the action of every element of `𝒜`. -/


instance (𝒜 : Set (Matrix.orthogonalGroup ι ℝ)) :
    IsSymmetricFunction 𝒜 (fun _ : ι → ℝ ↦ (0 : EReal)) := by
  refine
    { toIsProperExtendedRealFunction := ?_
      map_smul := ?_ }
  · refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · -- The constant zero function never attains `-∞`, so the first properness field is immediate.
      intro x
      simp
    · -- The zero vector lies in the effective domain because the function value there is finite.
      refine ⟨0, ?_⟩
      simp [effective_domain]
  · -- Symmetry follows because the function is constant, so both sides reduce to the same value.
    intro A hA x
    simp

end



end Recovery_F_9fe0aaee86c8cf614fba1fce
