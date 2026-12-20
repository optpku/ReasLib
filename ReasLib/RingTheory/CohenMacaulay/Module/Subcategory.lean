/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Cohen-Macaulay modules of fixed depth

For a Noetherian local ring and a natural number `d`,
`ModuleCat.cohenMacaulayOfDepth` singles out the finite Cohen-Macaulay modules
of depth `d`. This object property specifies a full subcategory of the module
category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open scoped ENat

universe u

namespace ModuleCat

/-- Finite Cohen-Macaulay `A`-modules whose depth is the natural number `d`. -/
def cohenMacaulayOfDepth
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (d : ℕ) :
    ObjectProperty (ModuleCat.{u} A) :=
  fun M ↦ Module.CohenMacaulay A M ∧ moduleDepth A M = (d : ℕ∞)

end ModuleCat
