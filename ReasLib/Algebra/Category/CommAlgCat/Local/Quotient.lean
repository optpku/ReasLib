/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.Algebra.Category.CommAlgCat.Local
public import ReasLib.RingTheory.LocalRing.Quotient

/-!
# Quotients in the category of local algebras

This module provides the quotient object of a local algebra base and its universal map to a
local algebra on which the defining ideal vanishes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace LocalAlgCat

variable (A : Type u) [CommRing A] [IsLocalRing A]

end LocalAlgCat
