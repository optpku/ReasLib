/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.AdicCompletion.LocalizationAway
public import ReasLib.RingTheory.AdicCompletion.Map

/-!
# Maps of completed principal localizations

A ring homomorphism `φ : A →+* B` induces
`completedPrincipalLocalization.map φ I f : A_{{f}} →+* B_{{φ f}}` by completing
`Localization.awayMap φ f` along the extended ideals of `I` and `I.map φ`.
-/

@[expose] public section

noncomputable section

universe u v

open AdicCompletion

namespace completedPrincipalLocalization

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

end completedPrincipalLocalization

