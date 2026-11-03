/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.LocalProperty

/-!
# The category of local algebras

This module defines the category of local algebras over a fixed commutative ring.
-/

@[expose] public section

open CategoryTheory

universe v₁ u₁ u v

variable (A : Type u) [CommRing A]

