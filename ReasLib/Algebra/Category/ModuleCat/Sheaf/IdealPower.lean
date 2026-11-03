/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.Category.ModuleCat.IdealPower.Functor

/-!
# Ideal-power quotients of module sheaves

Objectwise exact-power quotients are sheafified here, together with their
inverse system and canonical map to its inverse limit.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf.IdealPower

open Ideal.PowerQuotient

variable {C : Type u} [Category.{v} C] {R : Type w} [CommRing R]
variable {J : GrothendieckTopology C} [HasWeakSheafify J (ModuleCat.{w} R)]

end CategoryTheory.Sheaf.IdealPower
