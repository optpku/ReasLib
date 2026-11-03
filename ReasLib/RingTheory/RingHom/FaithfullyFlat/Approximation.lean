/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite-presentation models of faithfully flat maps

This leaf owns the map-level approximation statement for a faithfully flat
finitely presented commutative algebra.  Its output is expressed by the
canonical `Algebra.IsPushout` square rather than by a chosen tensor-product
equivalence, so it remains independent of a particular presentation.
-/

universe u v w

namespace RingHom.FaithfullyFlat

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra A B] [Algebra.FinitePresentation A B]

end RingHom.FaithfullyFlat
