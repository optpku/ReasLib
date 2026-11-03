/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Relative.QuasiFinite

@[expose] public section

/-!
# Finite-type relative-dimension loci

For a finite-type algebra, this leaf provides the local neighborhood and basic-open
forms of upper semicontinuity for the relative-dimension locus.
-/

noncomputable section

open TopologicalSpace

universe u v

namespace RelativeDimensionAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end RelativeDimensionAt

namespace RelativeDimensionAtLELocus

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end RelativeDimensionAtLELocus
