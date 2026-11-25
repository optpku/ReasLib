module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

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
