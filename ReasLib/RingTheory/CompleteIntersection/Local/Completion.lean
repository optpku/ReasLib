/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.AdicCompletion.LocalMap
public import ReasLib.RingTheory.CompleteIntersection.Local.GoodFactorization
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom

@[expose] public section

/-!
# Complete Intersections and Completion Maps

This leaf compares the regular-sequence kernel condition carried by a good factorization with
the 09QA complete-intersection homomorphism condition on the induced map between maximal-ideal
completions. The latter is independent of the finite-type local-complete-intersection predicate.
-/

universe u v

open IsLocalRing

namespace RingHom.GoodFactorization

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]
variable {f : A →+* B}

section Noetherian

variable [IsNoetherianRing A] [IsNoetherianRing B]

end Noetherian

end RingHom.GoodFactorization
