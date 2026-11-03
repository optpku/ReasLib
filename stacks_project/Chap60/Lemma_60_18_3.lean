/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Completed.HigherDirectImage
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CompletedCris

universe u v w

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {I : Ideal A} (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type v} [CommRing C] (f : A →+* C)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (h_pC : IsNilpotent (p : C))

/- Lemma 60.18.3 (1): the morphism of chaotic topoi
`g : Sh(Cris(C/A)ᵒᵖ) ⟶ Sh((Cris^∧(C/A))ᵒᵖ)` induced by `ofCrisOp`. -/

/- Lemma 60.18.3 (2): the value of `R^0 g_* F` at a completed object is the inverse limit
of its shifted `p`-adic quotient-stage system. -/

/- Lemma 60.18.3 (3): the value of `R^1 g_* F` at a completed object is the first derived
inverse limit of its shifted `p`-adic quotient-stage system. -/

/- Lemma 60.18.3 (4): the values of `R^n g_* F` at completed objects vanish for `n ≥ 2`. -/

