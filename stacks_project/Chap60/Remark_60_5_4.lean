/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import ReasLib.CategoryTheory.Pro.CrystallineCompletion
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open DividedPowers

universe u v

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {I : Ideal A} (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type v} [CommRing C] (f : A →+* C)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (h_pC : IsNilpotent (p : C))

/- Remark 60.5.4 (1): the completed crystalline category consists of complete
 divided-power rings over A with a surjection to C whose kernel is the divided-power ideal. -/
@[stacks 07KH] #check (CompletedCrisObject p A I γ C f hIC h_pC : Type (max u (v + 1)))

/- Remark 60.5.4 (2): the full subcategory on objects with nilpotent p is equivalent to Cris. -/

/- Remark 60.5.4 (3): stable prime-power quotients form an inverse system in Cris. -/

/- Remark 60.5.4 (4): each completed crystalline object is the limit of its prime-power quotients. -/

/- Remark 60.5.4 (5): the prime-power quotient system realizes a functor to pro-objects of Cris. -/

/- Remark 60.5.4 (6): the functor to pro-objects of Cris is full. -/

/- Remark 60.5.4 (7): the functor to pro-objects of Cris is faithful. -/

