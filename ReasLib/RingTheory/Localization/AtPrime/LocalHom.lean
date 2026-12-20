/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Counterexamples/LocalHom.lean
-/

module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-! # When localization at a prime is a local homomorphism -/

@[expose] public section

open IsLocalRing

namespace IsLocalization.AtPrime

/-- Localization of a local ring at a prime is a local homomorphism exactly at
its maximal ideal. This applies to any model of the localization. -/
@[stacks 0H70]
theorem isLocalHom_iff {R : Type*} [CommRing R] [IsLocalRing R] (p : Ideal R) [p.IsPrime]
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S p] [IsLocalRing S] :
    IsLocalHom (algebraMap R S) ↔ p = maximalIdeal R := by
  refine ((local_hom_TFAE (algebraMap R S)).out 1 5).trans ?_
  change (maximalIdeal S).under R = maximalIdeal R ↔ _
  rw [IsLocalization.AtPrime.under_maximalIdeal S p]

/-- For a local domain the map to its fraction field is local exactly when the
domain is a field. -/
theorem isLocalHom_bot_iff {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] :
    IsLocalHom (algebraMap R (Localization.AtPrime (⊥ : Ideal R))) ↔ IsField R := by
  rw [isLocalHom_iff (⊥ : Ideal R), eq_comm, isField_iff_maximalIdeal_eq]

end IsLocalization.AtPrime
