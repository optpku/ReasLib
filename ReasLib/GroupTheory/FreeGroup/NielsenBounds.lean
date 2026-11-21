module

public import ReasLib.GroupTheory.FreeGroup.NielsenSegments

public section

universe u

open FreeGroup
open scoped Pointwise Symmetrization

namespace FreeGroup.IsNReduced

variable {X : Type u} [DecidableEq X]
variable {U : Set (FreeGroup X)}

/-- If a list of elements from a Nielsen-reduced set and its inverses has no adjacent
cancellation, then the reduced norm of its product is at least the list length. -/
theorem norm_list_prod_ge_length
    (hU : IsNReduced U)
    (w : List (FreeGroup X))
    (hwU : ∀ u ∈ w, u ∈ U^{±1})
    (hchain : List.IsChain (fun u v ↦ u * v ≠ 1) w) :
    w.length ≤ w.prod.norm := by
  rcases hU.exists_prefix_middle_segments with ⟨a, m, hm_ne, _, hsurvives⟩
  sorry

/-- In a noncancelling product of elements of a Nielsen-reduced set and its inverses,
the reduced norm of each factor is bounded by the reduced norm of the total product. -/
theorem norm_le_norm_list_prod_of_mem (hU : IsNReduced U) (w : List (FreeGroup X))
    (hwU : ∀ u ∈ w, u ∈ U^{±1})
    (hchain : List.IsChain (fun u v ↦ u * v ≠ 1) w)
    {u : FreeGroup X} (hu : u ∈ w) :
    norm u ≤ norm w.prod := by
  sorry

end FreeGroup.IsNReduced

end
