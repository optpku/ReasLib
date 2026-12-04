/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.RingTheory.RingHom.Perfect.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.FiniteCohomology
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek

/-!
# Finiteness imports for upper shriek

This module re-exports finite polynomial presentations, perfect ring maps, and
derived coextension over commutative rings. It also collects the theory of finitely
generated modules and the full subcategories of derived categories defined by imposing
an object property on cohomology in every degree.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek

variable {R A : Type u} [CommRing R] [CommRing A]
  [IsNoetherianRing R] [IsNoetherianRing A]

end CategoryTheory.ModuleCat.UpperShriek
