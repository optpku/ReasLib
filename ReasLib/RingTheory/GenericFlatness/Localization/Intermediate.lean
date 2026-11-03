/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GenericFlatness.Localization

/-!
# Intermediate Presentations for Generic Flatness

This leaf packages the finite-presentation descent through an intermediate
algebra over a principal localization.  Polynomial presentations are one
important specialization, but the composition argument itself is independent
of the chosen presentation algebra.

@stack 051T
-/

@[expose] public section

universe u v w x

namespace GenericFlatness.LocalizationCondition

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommMonoid M] [Module S M]

end GenericFlatness.LocalizationCondition
