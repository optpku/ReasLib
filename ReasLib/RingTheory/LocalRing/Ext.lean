/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic


/-!
# Ext over local rings

This module collects the Ext groups for modules, module torsion, and the residue
field of a local ring. It also re-exports finite-dimensional linear algebra
and the associated graded ring and module constructions for ideal-adic
filtrations.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A]

end IsLocalRing
