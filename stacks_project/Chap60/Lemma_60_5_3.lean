/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.DividedPowers.Thickening.FiniteColimits

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {I : Ideal A} (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type v} [CommRing C] (f : A →+* C)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (h_pC : IsNilpotent (p : C))

/- Lemma 60.5.3 (1): in Situation 60.5.1, `CRIS(C/A)` has finite products. -/

/- Lemma 60.5.3 (2): `CRIS(C/A)` has all finite nonempty colimits. -/

/- Lemma 60.5.3 (3): the affine crystalline assignment (60.5.2.1) commutes
with finite nonempty colimits. -/

/- Lemma 60.5.3 (4): `Cris(C/A)` has all finite nonempty colimits. -/

/- Lemma 60.5.3 (5): the inclusion `Cris(C/A) ⥤ CRIS(C/A)` commutes with
finite nonempty colimits. -/

