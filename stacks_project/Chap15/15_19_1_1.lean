/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Locus.Closed
import StacksCheckRecall

/-!
15.19.1.1 (05LQ): the flatness condition on every prime of
`V(I'.map (algebraMap R' S') + J')` is the corresponding closed-subset inclusion in the
flat-over-base locus.

@stack 05LQ
-/

@[expose] public section

open Ideal PrimeSpectrum

universe u v w

variable {R' : Type u} {S' : Type v} {M' : Type w}
variable [CommRing R'] [CommRing S'] [Algebra R' S']
variable [AddCommGroup M'] [Module S' M'] [Module R' M'] [IsScalarTower R' S' M']
variable (I' : Ideal R') (J' : Ideal S')

local notation "K'" => I'.map (algebraMap R' S') + J'

/- 15.19.1.1 (05LQ): primewise flatness on `V(I'S' + J')`. -/

/- Canonical locus form of the same source condition. -/
#check zeroLocus (K' : Set S') ⊆ Module.flatOverBaseLocus R' S' M'
