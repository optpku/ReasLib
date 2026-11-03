/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness descent along injective integral maps

This leaf records flatness descent for modules finitely presented over a polynomial algebra.

@stack 0534
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module.Flat.Integral

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.IsIntegral R S]

end Module.Flat.Integral
