/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Shift.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction

/-!
# Shifts and derived change of scalars

This module re-exports the derived extension–restriction adjunction and
the infrastructure for derived coextension, the right adjoint to derived
restriction. It also exposes the categorical construction that transfers
compatibility with shifts across an adjunction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]

end CategoryTheory.ModuleCat
