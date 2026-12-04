/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact

/-!
# Monoidal change of rings for modules

This module re-exports the monoidal adjunction for extension and restriction of scalars
along a homomorphism of commutative rings, as well as monoidal natural transformations.
It also re-exports exactness results for change of rings. Restriction of scalars is exact,
and extension of scalars along a commutative ring map is exact precisely when the map is flat.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat

end ModuleCat
