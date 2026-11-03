/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.AdicCompletion
public import ReasLib.RingTheory.AdicCompletion.Quotient.Ideal
public import ReasLib.RingTheory.AdicCompletion.PrincipalMaps
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits KaehlerDifferential.DeRham

universe u

namespace DividedPowerDifferential

variable {A B : Type u} [CommRing A] [CommRing B]
variable (f : A →+* B) {J : Ideal B} (δ : DividedPowers J) (p : ℕ) [Fact (Nat.Prime p)]
variable [Algebra (Int.LocalizationAtPrime p) A]
variable (h_nilpotent : IsNilpotent (p : B ⧸ J))

/-- Completion of the original divided-power differential module, with its original-ring action. -/
abbrev originalCompletion : ModuleCat.{u} B :=
  ModuleCat.of B (AdicCompletion (Ideal.span {(p : B)}) (dividedPowerDifferential f δ))

end DividedPowerDifferential
