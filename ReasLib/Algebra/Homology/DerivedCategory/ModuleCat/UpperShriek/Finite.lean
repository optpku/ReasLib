/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.InvertibleKernel
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.Composition

/-!
# Upper shriek for finite ring maps

This module gathers the definition of a finite ring map, the derived coextension
imports for a ring map with invertible kernel, and the polynomial presentation
constructions for composition. These include the identification of an iterated
polynomial ring with a polynomial ring in the two blocks of variables.
-/

@[expose] public section

open CategoryTheory
noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

variable {R A : Type u} [CommRing R] [CommRing A]

end CategoryTheory.ModuleCat.UpperShriek.Presentation
