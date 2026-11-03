/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.SquareZero.Split
public import ReasLib.RingTheory.RingHom.SquareZero.IsoClass

/-!
# Classification of square-zero algebra extensions

The split identity-diagram solution identifies isomorphism classes of relative
square-zero extensions with the naive cotangent Ext¹ group.
-/

@[expose] public section

noncomputable section

universe u

namespace RingHom.SquareZeroExtension

variable (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

end SquareZeroExtension

end RingHom
