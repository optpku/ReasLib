/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.DeriveFintype

/-!
# The Klein bottle group

This file defines the Klein bottle group by the presentation
`⟨a, b | aba⁻¹b = 1⟩`, in which conjugation by `a` inverts `b`.
`KleinBottle.relator_eq_one` verifies that the quotient map sends the defining
relator to the identity.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace KleinBottle

/-- The two standard generators in the usual presentation of the Klein bottle group. -/
inductive Generator
  | a
  | b
  deriving DecidableEq, Fintype

/-- The standard Klein bottle relator `aba⁻¹b` in the free group on the two generators. -/
abbrev relator : FreeGroup Generator :=
  let a := FreeGroup.of Generator.a
  let b := FreeGroup.of Generator.b
  a * b * a⁻¹ * b

/-- The standard presentation `⟨a, b | aba⁻¹b = 1⟩` of the Klein bottle group. -/
abbrev Group := PresentedGroup ({relator} : Set (FreeGroup Generator))

/-- The quotient map sends the defining relator of the Klein bottle group to the identity. -/
-- The quotient map kills every element of the relator set, here the singleton containing aba⁻¹b.
theorem relator_eq_one :
    PresentedGroup.mk ({relator} : Set (FreeGroup Generator)) relator = (1 : Group) := by
  exact PresentedGroup.one_of_mem (by simp)

end KleinBottle
