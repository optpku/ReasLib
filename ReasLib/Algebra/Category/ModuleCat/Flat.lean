/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Monoidal.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat objects in `ModuleCat`

This file identifies algebraic flatness of a module with flatness of the corresponding object in
the monoidal category of modules.  The categorical predicate remains the shared owner; the
algebraic predicate is its concrete `ModuleCat` view.

@stack 064K
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The object property on `ModuleCat R` defined by algebraic flatness over `R`. -/
@[stacks 0D2I "flat module object property"]
def flat (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Module.Flat R M

/-- The full subcategory of algebraically flat `R`-modules. -/
@[stacks 0D2I "category of flat modules"]
abbrev Flat (R : Type u) [CommRing R] := (flat.{u, v} R).FullSubcategory

/- The following two declarations are categorical adapters, not a second owner of flatness. -/

end ModuleCat
