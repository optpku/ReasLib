/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic

/-!
# Choosing explicit quasi-inverses

This file isolates the choice boundary between `Functor.IsEquivalence` and explicit
`Functor.QuasiInverse` data.
-/

@[expose] public section

universe vA uA vB uB

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]

/-- Package an explicit proof that a functor is an equivalence as mathlib's chosen equivalence.

Unlike `Functor.asEquivalence`, this bridge takes the proposition as ordinary data. This is the
appropriate interface when two independent criteria can prove equivalence and registering both
as global instances would create an overlapping typeclass path. -/
noncomputable def asEquivalenceOf (F : A ⥤ B) (h : F.IsEquivalence) : A ≌ B :=
  @Functor.asEquivalence _ _ _ _ F h

/-- Choose explicit quasi-inverse data for a functor carrying mathlib's canonical
`Functor.IsEquivalence` property. The choice boundary is exactly mathlib's `F.asEquivalence`;
consumers should use the projections below rather than unfold that construction. -/
noncomputable def asQuasiInverse (F : A ⥤ B) [F.IsEquivalence] :
    QuasiInverse F :=
  QuasiInverse.ofEquivalence F.asEquivalence

/-- Choose explicit quasi-inverse data from an equivalence proof supplied as an ordinary
argument. This avoids installing a proof-local instance at reuse sites. -/
noncomputable def asQuasiInverseOf (F : A ⥤ B) (h : F.IsEquivalence) :
    QuasiInverse F :=
  @asQuasiInverse _ _ _ _ F h

end CategoryTheory.Functor
