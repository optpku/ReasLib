/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.DirectLimit.Algebra.FlatLocus
public import ReasLib.RingTheory.Flat.Locus.Descent
public import ReasLib.RingTheory.Flat.LocalAlgebra.Flattening

/-!
# Preservation properties of the local-algebra flattening functor

This module records invariance under flat morphisms and preservation of filtered colimits for the
local-algebra flattening functor.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace LocalAlgCat.Flattening

variable (A : Type u) (B : Type v) (M : Type w)
variable [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
variable [Algebra A B] [IsLocalHom (algebraMap A B)]
variable [AddCommGroup M] [Module B M]

namespace IsFlatAtClosedPoint

end IsFlatAtClosedPoint

end LocalAlgCat.Flattening
