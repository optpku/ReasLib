module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import ReasLib.GroupTheory.FreeGroup.Nielsen

public section

universe u

open FreeGroup
open scoped Pointwise Symmetrization

namespace FreeGroup.IsNReduced

variable {X : Type u} [DecidableEq X]
variable {U : Set (FreeGroup X)}


/-- For an N-reduced set of free-group elements, each symmetrized element has a nonempty middle
segment and a prefix decomposition that remains exposed in products without adjacent cancellation. -/
theorem exists_prefix_middle_segments
    (hU : IsNReduced U) :
    ∃ a m : FreeGroup X → List (X × Bool),
      (∀ ⦃u : FreeGroup X⦄, u ∈ U^{±1} → m u ≠ []) ∧
      (∀ ⦃u : FreeGroup X⦄, u ∈ U^{±1} →
        u.toWord = a u ++ m u ++ invRev (a u⁻¹)) ∧
      ∀ (s t : List (FreeGroup X)) (u : FreeGroup X),
        (∀ v ∈ s ++ u :: t, v ∈ U^{±1}) →
        List.IsChain (fun u v : FreeGroup X ↦ u * v ≠ 1) (s ++ u :: t) →
        (s ++ u :: t).prod.toWord =
          ((s.prod * FreeGroup.mk (a u)).toWord ++
            m u ++
            (FreeGroup.mk (invRev (a u⁻¹)) * t.prod).toWord) := by
  sorry

end FreeGroup.IsNReduced

end
