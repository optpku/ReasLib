/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Conj

/-!
# Conjugacy to one's own inverse

`Set.NoConjToOwnInv` is the condition that each element of a subset of a
group lies in a different conjugacy class from its inverse. The accompanying
lemma specializes this condition to a member of the subset.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 5.
-/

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
