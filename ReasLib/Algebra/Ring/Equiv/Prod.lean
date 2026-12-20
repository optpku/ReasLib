/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Product ring equivalences

This leaf adds the ring and algebra forms of splitting a dependent product at
one chosen coordinate. Mathlib owns the underlying type equivalence
`Equiv.piSplitAt`; the declarations below retain its ring structure and expose
the projection and scalar-transport formulas needed by product decompositions.
-/

universe u v w x y

namespace RingEquiv.Pi

variable {ι : Type u}

/-- Split a dependent product of rings into a chosen coordinate and the product of all remaining
coordinates. This is the `RingEquiv` refinement of `Equiv.piSplitAt`. -/
def splitAt [DecidableEq ι] (i : ι) (Y : ι → Type v)
    [∀ j, NonAssocSemiring (Y j)] :
    (∀ j, Y j) ≃+* Y i × ((j : { j : ι // j ≠ i }) → Y j.1) where
  toEquiv := Equiv.piSplitAt i Y
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end RingEquiv.Pi

namespace RingEquiv.Prod

variable {K : Type u} {T : Type v} {C : Type w} {B : Type x}
variable [CommSemiring K] [Semiring T] [CommSemiring C] [CommSemiring B]
variable [Algebra K T]

/-- The canonical `K`-algebra structure on the second factor of a ring equivalence
`T ≃+* C × B`, obtained by transporting the scalar map through the second projection. -/
def secondAlgebra (E : T ≃+* (C × B)) : Algebra K B :=
  (((RingHom.snd C B).comp E.toRingHom).comp (algebraMap K T)).toAlgebra

end RingEquiv.Prod
