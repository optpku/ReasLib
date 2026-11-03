/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Branches.Comparison
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.109.1 (0C28)

@stack 0C28
-/

open IsLocalRing

universe u v w

-- Lemma 15.109.1 (1), surjectivity on minimal primes from the completion to a henselization.
section

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {Ah : Type v} [CommRing Ah] [Algebra A Ah] [IsHenselizationOf A Ah]

end

-- Lemma 15.109.1 (2), branch number does not decrease under completion.
section

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {Ah : Type v} [CommRing Ah] [Algebra A Ah] [IsHenselizationOf A Ah]

end

-- Lemma 15.109.1 (3), geometric branch number does not decrease under completion.
section

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {Ash : Type v} [CommRing Ash] [Algebra A Ash]
variable [IsStrictHenselizationOf A Ash]
variable {Ahatsh : Type w} [CommRing Ahatsh]
variable [Algebra (AdicCompletion (maximalIdeal A) A) Ahatsh]
variable [IsStrictHenselizationOf (AdicCompletion (maximalIdeal A) A) Ahatsh]

end
