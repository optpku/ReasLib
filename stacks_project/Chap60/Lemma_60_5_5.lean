/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.DividedPowers.Envelope.Crystalline
public import stacks_project.Chap60.Lemma_60_5_5_Stages
public import stacks_project.Chap60.Lemma_60_5_5_Completion

@[expose] public section

universe u

namespace DividedPowers.PAdic

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (A P : Type u) [CommRing A] [CommRing P]
variable (I : Ideal A) (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable [Algebra A P]
variable (C : Type u) [CommRing C]
variable (f : A →+* C) (π : P →+* C)
variable (hπ_A : π.comp (algebraMap A P) = f)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (J : Ideal P) (hJ : J = RingHom.ker π)
variable (hIJ : Ideal.map (algebraMap A P) I ≤ J)

/- Lemma 60.5.5 (1) -/

/- Lemma 60.5.5 (2) -/

/- Lemma 60.5.5 (3) -/

/- Lemma 60.5.5 (4) -/

/- Lemma 60.5.5 (5) -/

end DividedPowers.PAdic
