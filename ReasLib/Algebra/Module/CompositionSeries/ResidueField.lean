/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.CompositionSeries.Factor
public import ReasLib.RingTheory.LocalRing.ResidueField.Over

/-!
# Residue degrees of composition factors

This file connects the canonical annihilator point of a composition factor to
the residue-degree API over a local base ring.

@stack 02M0
-/

@[expose] public section

universe u v w

open IsLocalRing

namespace Module.CompositionSeries.Factor

variable {A : Type u} {B : Type v} {M : Type w}
variable [CommRing A] [CommRing B] [IsLocalRing A] [Algebra A B]
variable [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

end Module.CompositionSeries.Factor
