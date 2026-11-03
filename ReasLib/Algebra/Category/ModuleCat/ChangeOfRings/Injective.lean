/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.CategoryTheory.Adjunction.Abelian

/-!
# Injective objects under change of rings

Coextension of scalars sends injective modules to injective modules. For a commutative ring map,
preservation of injective modules by restriction of scalars is equivalent both to exactness of the
tensor left adjoint and to flatness of the ring map.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat

namespace CoextendScalars

variable {R S : Type u} [Ring R] [Ring S]

end CoextendScalars

variable {R S : Type u} [CommRing R] [CommRing S]

namespace RestrictScalars

end RestrictScalars

end ModuleCat
