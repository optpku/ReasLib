/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Henselian
public import ReasLib.Algebra.Category.CommAlgCat.Local.Quotient
public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.RingTheory.Flat.LocalAlgebra.Flattening

/-!
# Corepresentability of local flattening conditions

This module relates pointwise closed-fiber flatness after local base change to
corepresentability by quotients of the base local ring.
-/

@[expose] public section

open CategoryTheory

universe u w

namespace LocalAlgCat.Flattening

variable (A : Type u) (B : Type u) (M : Type w)
variable [CommRing A]
variable [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
variable [AddCommGroup M] [Module B M]

end LocalAlgCat.Flattening
