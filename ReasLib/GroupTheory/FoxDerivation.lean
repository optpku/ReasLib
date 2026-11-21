module
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

public section

universe u

/-- The integral group ring of the free group on a type `X`. -/
abbrev FreeGroupRing (X : Type u) := MonoidAlgebra ℤ (FreeGroup X)

/-- A Fox derivation of the integral group ring of a group `G` is a `ℤ`-linear endomorphism
that satisfies the counit-weighted Fox product rule
`D (u * v) = ε(v) • D u + u * D v` for all `u` and `v`, where `ε` is the
augmentation morphism of the group ring. -/
def IsFoxDerivation {G : Type u} [Group G]
    (D : Module.End ℤ (MonoidAlgebra ℤ G)) : Prop :=
  ∀ u v, D (u * v) = Bialgebra.counitAlgHom ℤ (MonoidAlgebra ℤ G) v • D u + u * D v

namespace IsFoxDerivation

/-- A Fox derivation annihilates the multiplicative unit. -/
theorem map_one_eq_zero {G : Type u} [Group G]
    {D : Module.End ℤ (MonoidAlgebra ℤ G)} (hD : IsFoxDerivation D) :
    D 1 = 0 := by
  have h : D 1 + D 1 = D 1 + 0 := by
    simpa [add_comm] using (hD 1 1).symm
  exact add_left_cancel h

end IsFoxDerivation
