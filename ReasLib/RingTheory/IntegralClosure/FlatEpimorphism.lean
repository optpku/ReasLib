/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import ReasLib.RingTheory.Algebra.IsEpi.TensorSquare
public import ReasLib.RingTheory.WeakDimension
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Integral closure along flat injective epimorphisms

A flat injective ring epimorphism out of a ring of weak dimension at most one
has no new integral elements.

@stack 092V
-/

universe u v

namespace Algebra.IsEpi

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end Algebra.IsEpi
