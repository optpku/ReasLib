/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.EilenbergWatts
public import ReasLib.Algebra.Category.ModuleCat.ProductPower
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Ring.Prod

/-!
# An additive functor that swaps scalar factors

The automorphism of `ℤ × ℤ` interchanging the factors gives a restriction-of-scalars
endofunctor on modules. The functor preserves addition of morphisms. On the regular
module, it sends multiplication by `(1, 0)` to the same underlying map, while
`(1, 0)` acts on the new module by multiplication by `(0, 1)`. This illustrates
the distinction between additivity and linearity over the base ring in the
Eilenberg–Watts comparison.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits

namespace ModuleCat

/-- Restriction of scalars along the factor-swapping automorphism of `ℤ × ℤ`. -/
noncomputable abbrev restrictScalars_prodComm :
    ModuleCat.{u} (ℤ × ℤ) ⥤ ModuleCat.{u} (ℤ × ℤ) :=
  restrictScalars (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom

/-- Additivity of restriction of scalars along the factor-swapping automorphism. -/
noncomputable def restrictScalars_prodComm_additive :
    restrictScalars_prodComm.{u}.Additive := inferInstance

end ModuleCat
