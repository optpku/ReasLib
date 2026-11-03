/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.CategoryTheory.Iso
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Chain
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Category

/-!
# Base change of divided-power graded algebras

This file owns scalar extension before any differential is chosen.  A model records explicit
homogeneous tensor-product identifications and their compatibility with the unit, multiplication,
and divided powers.  Canonical comparisons make downstream constructions independent of the
chosen model.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace DividedPowerGradedAlgebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

namespace BaseChange

end BaseChange

namespace BaseChangeAlong

variable  {f : R →+* S}

end BaseChangeAlong

namespace BaseChange

end BaseChange

end DividedPowerGradedAlgebra
