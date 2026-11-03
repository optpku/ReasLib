/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Relative.Transport

@[expose] public section

/-!
# Base change of relative-dimension loci

This leaf owns the comparison of bounded relative-dimension loci with their
arbitrary tensor-product base changes.  The base-changed tensor product is
viewed through mathlib's canonical left `R'`-algebra, so consumers need no
additional tensor-product instance setup.

@stack 00QI
-/

noncomputable section

open scoped TensorProduct

universe u v w

variable {R : Type u} {S : Type v} {R' : Type w}
variable [CommRing R] [CommRing S] [CommRing R']
variable [Algebra R S] [Algebra R R']

namespace RelativeDimensionAtLELocus

end RelativeDimensionAtLELocus
