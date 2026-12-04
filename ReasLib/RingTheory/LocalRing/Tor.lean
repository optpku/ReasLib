/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic

/-!
# Tor and associated graded modules over local rings

This module re-exports notation for the derived functors `Tor` of tensor
product, along with the abelian and projective module theory used to study them.
It also provides the residue field of a local ring, finite-dimensional rank, and
the associated graded ring and modules for an ideal-adic filtration.
-/

@[expose] public section

noncomputable section

universe u

namespace IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A]

end IsLocalRing
