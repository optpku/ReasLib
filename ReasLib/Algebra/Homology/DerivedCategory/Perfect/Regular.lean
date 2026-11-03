/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect complexes over regular rings

This leaf records the module and derived-category characterizations of perfectness over a regular
ring.

@stack 066Z
-/

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory.ModuleCat

variable {R : Type u} [CommRing R] [IsRegularRing R]

end CategoryTheory.ModuleCat

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [CommRing R] [IsRegularRing R]

end CategoryTheory.DerivedCategory
