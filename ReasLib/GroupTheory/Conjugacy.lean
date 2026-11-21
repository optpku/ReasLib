module

public import Mathlib.Algebra.Group.Conj

@[expose] public section

universe u

set_option autoImplicit false

namespace Set

variable {F : Type u} [Group F]

/-- A subset of a group satisfies `NoConjToOwnInv` if none of its elements is conjugate to
its own inverse. -/
def NoConjToOwnInv (R : Set F) : Prop :=
  ∀ ⦃r : F⦄, r ∈ R → ¬ IsConj r r⁻¹

/-- A member of a set satisfying `NoConjToOwnInv` is not conjugate to its own inverse. -/
theorem NoConjToOwnInv.not_isConj_inv {R : Set F} (hR : R.NoConjToOwnInv) {r : F}
    (hr : r ∈ R) : ¬ IsConj r r⁻¹ :=
  hR hr

end Set
