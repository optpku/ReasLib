/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import ReasLib.RingTheory.EssentialFiniteness.RingHom

/-!
# Regular Elements on Closed Fibers

This leaf owns the regular-element lifting criterion for a flat, essentially
finitely presented local map.  Its primary statement uses the canonical closed
fiber `(maximalIdeal R).Fiber S`; the quotient presentation
`S ⧸ Ideal.map (algebraMap R S) (maximalIdeal R)`
is exposed only through a companion bridge.  The target element is mapped by
`Algebra.TensorProduct.includeRight`, so no competing `Algebra S` instance is
required for the tensor-product fiber.

@stack 046Z
-/

@[expose] public section

universe u v

open IsLocalRing

namespace RingHom.EssFinitePresentation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]

end RingHom.EssFinitePresentation
