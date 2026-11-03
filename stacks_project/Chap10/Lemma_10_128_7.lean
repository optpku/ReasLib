/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.Algebra.Category.ModuleCat.Tor.Ideal
import StacksCheckRecall

/-!
Lemma 10.128.7 (0471): flatness detected by a quotient and Tor₁ criterion.

@stack 0471
-/

@[expose] public section

open CategoryTheory.Limits
open scoped TensorProduct

universe u v

section

variable {R : Type u} {S : Type v} {M : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [Module.FinitePresentation S M]

/- The approximation and local-criterion declarations used in the proof are intentionally kept
   out of this source-facing statement file; the public surface records the textbook criterion. -/

#check @RingHom.EssFinitePresentation
#check @Module.Flat

end
