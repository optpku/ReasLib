/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Torsion-freeness of abstract free groups

The isomorphism with a free group on generators transfers multiplicative
torsion-freeness to any group equipped with `IsFreeGroup`. In particular, an
element whose nonzero integer power is the identity must itself be the identity.
-/

@[expose] public section

universe u

namespace IsFreeGroup

/-- An abstract free group is multiplicatively torsion-free. -/
instance instIsMulTorsionFree {F : Type u} [Group F] [IsFreeGroup F] : IsMulTorsionFree F := by
  let e := IsFreeGroup.toFreeGroup F
  exact Function.Injective.isMulTorsionFree e.toMonoidHom e.injective

/-- In a free group, a nonzero integer power equal to one forces the element to be one. -/
theorem eq_one_of_zpow_eq_one {F : Type u} [Group F] [IsFreeGroup F]
    (w : F) (n : ℤ) (hn : n ≠ 0) (hpow : w ^ n = 1) : w = 1 := by
  exact (IsMulTorsionFree.zpow_eq_one_iff_left hn).mp hpow

end IsFreeGroup

end
