/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Relative.FiniteType

@[expose] public section

/-!
# Finite-presentation relative-dimension loci

This leaf owns the global topological finiteness properties of a bounded
relative-dimension locus for a finitely presented algebra.
-/

noncomputable section

universe u v

namespace RelativeDimensionAtLELocus

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end RelativeDimensionAtLELocus
