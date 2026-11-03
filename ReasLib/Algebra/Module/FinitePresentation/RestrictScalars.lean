/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Presentation and Restriction of Scalars

This file records finite presentation for a compatible module under change of scalars. Finite-type
scalar extension gives the forward direction. If the scalar algebra is finitely presented as a
module, finite presentation is equivalent before and after restriction of scalars.
-/

@[expose] public section

universe u v w

namespace Module.FinitePresentation

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

end Module.FinitePresentation
