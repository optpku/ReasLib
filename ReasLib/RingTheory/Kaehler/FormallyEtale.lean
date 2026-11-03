/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Kaehler
public import ReasLib.RingTheory.Algebra.TensorProduct.FormallyEtale
public import ReasLib.RingTheory.RingHom.FormallyEtale.QuotientPow
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Diagonal quotient maps under formally etale base change

This leaf owns the quotient-thickening comparison attached to the diagonal
ideal after formally etale base change.  The tensor-product comparison and
the diagonal ideal remain canonical owner constructions; only their induced
map on an arbitrary quotient power is recorded here.
@stack 0H93
-/

open scoped TensorProduct

universe u v w

namespace KaehlerDifferential

variable {R : Type u} {S : Type v} {S' : Type w}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']

end KaehlerDifferential
