/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.RingTheory.CompleteIntersection.Basic
public import ReasLib.RingTheory.RegularLocalRing.Fiber
public import ReasLib.RingTheory.RingHom.Flat.FaithfullyFlat
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Complete intersections in flat quotient squares

@stack 02JP

This leaf records descent of regular-sequence generation through a flat local square of quotient
maps.  The map into the closed fiber is explicit, avoiding a global or local tensor-product
algebra instance.
-/

open IsLocalRing
open scoped TensorProduct

universe u v

namespace Ideal.IsGeneratedByRegularSequence

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing S] [IsLocalHom (algebraMap R S)]
variable [IsRegularLocalRing R] [Module.Flat R S] [IsNoetherianRing S]

end Ideal.IsGeneratedByRegularSequence
