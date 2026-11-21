module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import ReasLib.GroupTheory.Nielsen

public section

universe u

open scoped Pointwise

namespace Set

/-- The symmetrization `U^{±1}` of a set of elements of a group. -/
def symmetrization {α : Type*} [Group α] (U : Set α) : Set α :=
  U ∪ U⁻¹

end Set

namespace Symmetrization

scoped notation:max U "^{±1}" => Set.symmetrization U

end Symmetrization

open scoped Symmetrization

namespace FreeGroup

variable {X : Type u} [DecidableEq X]

/-- A subset of a free group is `N`-reduced when the Nielsen conditions `(N0)` through `(N2)` hold
for all elements of `U^{±1}`. -/
class IsNReduced (U : Set (FreeGroup X)) : Prop where
  /-- Condition `(N0)`: every element of `U^{±1}` is nontrivial. -/
  n0 {u : FreeGroup X} (hu : u ∈ U^{±1}) : u ≠ 1
  /-- Condition `(N1)`: whenever `uv ≠ 1`, the reduced length of `uv` is at least the reduced
  length of each factor. -/
  n1 {u v : FreeGroup X} (hu : u ∈ U^{±1}) (hv : v ∈ U^{±1}) (huv : u * v ≠ 1) :
      max (norm u) (norm v) ≤ norm (u * v)
  /-- Condition `(N2)`: if neither adjacent product is trivial, then the reduced length of the
  triple product is strictly larger than `|u| - |v| + |w|`. -/
  n2 {u v w : FreeGroup X}
      (hu : u ∈ U^{±1})
      (hv : v ∈ U^{±1})
      (hw : w ∈ U^{±1})
      (huv : u * v ≠ 1)
      (hvw : v * w ≠ 1) :
      (norm u : ℤ) - norm v + norm w < norm (u * v * w)

/-- The empty subset of a free group is `N`-reduced. -/
theorem isNReduced_empty : IsNReduced (∅ : Set (FreeGroup X)) where
  n0 := by
    intro u hu
    rcases hu with hu | hu <;> cases hu
  n1 := by
    intro u v hu hv huv
    rcases hu with hu | hu <;> cases hu
  n2 := by
    intro u v w hu hv hw huv hvw
    rcases hu with hu | hu <;> cases hu

namespace IsNReduced

variable {U : Set (FreeGroup X)}

/-- Every element of an `N`-reduced subset is nontrivial. -/
theorem term_ne_one (hU : IsNReduced U) {u : FreeGroup X} (hu : u ∈ U) :
    u ≠ 1 :=
  hU.n0 (Or.inl hu)

end IsNReduced

/-- Every finite list of words in a free group is related by Nielsen
transformations to a list whose entries form an `N`-reduced set. -/
theorem exists_nielsen_transform_to_n_reduced (U : List (FreeGroup X)) :
    ∃ V, nielsen_transforms_to U V ∧ IsNReduced (Set.range V.get) := by
  sorry

end FreeGroup
