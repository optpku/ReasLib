/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.Quotient.Colon
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.RingTheory.Ideal.Oka
import Mathlib.Tactic.CrossRefAttribute

/-!
# Oka families from module quotients

An extension-closed property of modules that contains zero produces an Oka family by evaluating
the property on ideal quotients.  Closure under isomorphisms is a consequence of these two
hypotheses, so it is deliberately absent from the public signature.

@stack 0G1N
-/

@[expose] public section

open CategoryTheory

universe u

namespace Ideal.IsOka

variable {A : Type u} [CommRing A]

end Ideal.IsOka
