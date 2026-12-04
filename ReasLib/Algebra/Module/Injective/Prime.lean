/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Hull
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Injective hulls and localization at prime ideals

This module reexports injective hulls, biproducts of modules, and localization of
modules at prime ideals. It also provides the residue field of a prime ideal,
viewed both as the residue field of the local ring and as the fraction field
of the quotient by that prime.
-/

@[expose] public section

universe u v

namespace LinearMap.IsInjectiveHull

end LinearMap.IsInjectiveHull
