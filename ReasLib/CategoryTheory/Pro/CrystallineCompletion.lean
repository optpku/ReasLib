/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import ReasLib.CategoryTheory.Pro.Presentation

/-!
# Crystalline completion and pro-objects

This module re-exports the theory of `p`-adically complete divided-power thickenings, whose
surjections onto the target ring have the distinguished divided-power ideal as their kernel.
It also re-exports the presentation of pro-objects by cofiltered diagrams, including the
limit-colimit formula for morphisms between such presentations.
-/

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

