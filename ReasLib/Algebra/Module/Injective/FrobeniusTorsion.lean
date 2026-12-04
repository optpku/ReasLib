/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.Algebra.Module.Injective.Hull

/-!
# Frobenius, ideal-power torsion, and injective hulls

This module re-exports the Frobenius API in prime characteristic and
predicates for modules whose elements are killed by powers of an ideal.
It also collects injective hulls, direct sums, change of rings for modules,
and the definition of a regular local ring.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Module

end Module
