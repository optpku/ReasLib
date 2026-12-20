/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.PrincipalCompletion
public import ReasLib.RingTheory.AdicCompletion.QuotientSystem.Limits
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Adic completion and divided power differentials

For a ring map `A → B`, this file names the relative Kähler modules of `B` and of its
completion at the ideal `(p)`, viewing the latter as a `B`-module by restriction of
scalars. It also defines the inverse system of quotients of the original divided power
differential module by the positive powers of `(p)`.

When `p` is nilpotent modulo the divided power ideal, `offsetIndex` shifts each positive
index by the stable offset for the principal powers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DividedPowerDifferential

variable {A B : Type u} [CommRing A] [CommRing B]
variable (f : A →+* B) {J : Ideal B} (δ : DividedPowers J) (p : ℕ)
variable (h_nilpotent : IsNilpotent (p : B ⧸ J))

/-- The positive index shifted by the stable principal-power offset. -/
noncomputable def offsetIndex (e : ℕ+) : ℕ+ :=
  ⟨(e : ℕ) + DividedPowers.PrincipalCompletion.stableOffset p h_nilpotent,
    Nat.add_pos_left e.pos _⟩

/-- The Kähler module for the specified ring homomorphism. -/
noncomputable abbrev originalKaehlerModule : ModuleCat.{u} B :=
  -- Local instance justification (noncanonical choice): the Kähler module depends on the explicit base map f rather than an ambient algebra.
  letI : Algebra A B := f.toAlgebra
  ModuleCat.of B (KaehlerDifferential A B)

/-- The completed relative Kähler module, restricted to the original ring. -/
noncomputable abbrev completedKaehlerModule : ModuleCat.{u} B :=
  let R := AdicCompletion (Ideal.span {(p : B)}) B
  let q : B →+* R := algebraMap B R
  -- Local instance justification (noncanonical choice): the completion's base algebra is the composite of f with the completion homomorphism.
  letI : Algebra A R := (q.comp f).toAlgebra
  (ModuleCat.restrictScalars q).obj (ModuleCat.of R (KaehlerDifferential A R))

/-- The positive principal-power quotient system of the original divided-power differential. -/
noncomputable abbrev originalSystem : PNatInverseSystem (ModuleCat.{u} B) :=
  -- Local instance justification (noncanonical choice): the original differential depends on the explicitly specified base map f.
  letI : Algebra A B := f.toAlgebra
  AdicCompletion.positiveQuotientSystem (Ideal.span {(p : B)})
    (KaehlerDifferential.DeRham.dividedPowerDifferential f δ)

variable [Fact (Nat.Prime p)] [Algebra (Int.LocalizationAtPrime p) A]

end DividedPowerDifferential
