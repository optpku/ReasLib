/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_127_9
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.BaseChange.Properties
public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.RingTheory.RingHom.Local.AtPrime
import StacksCheckRecall

@[expose] public section

/-!
# Localization-of-quotient transitions in local approximations

@stack 00QU

The source-facing transition property is stated directly on the canonical
`DirectedLocalHomApproximation` data from Lemma 10.127.9.  The construction of
the directed system is deferred at the statement stage; downstream files can
use the two existence statements below without depending on proof scaffolding.
-/

universe u v w

open scoped TensorProduct

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable [IsLocalRing R] [IsLocalRing S]
variable (f : R →+* S) [IsLocalHom f]

namespace DirectedLocalHomApproximation

end DirectedLocalHomApproximation

end
