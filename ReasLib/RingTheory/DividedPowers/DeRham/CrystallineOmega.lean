/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.QuotientSystem
public import ReasLib.RingTheory.AdicCompletion.QuotientSystem.Limits
import Mathlib.Data.Nat.Prime.Basic

/-!
# Completed relative divided-power differentials

For a ring map `A →+* D` and a divided-power ideal of `D`, this module defines
`crystallineOmegaD` as the `p`-adic completion of the relative divided-power
differential module. The completed derivation is the relative divided-power
derivation followed by the canonical map to the completion.

The module also defines the inverse system of differential modules modulo
positive powers of `p` with its first `2 * n` stages removed, and constructs
the restriction map from the full inverse limit to the limit over this tail.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

/-- The p-adic completion of the relative divided-power differential module
attached to a ring homomorphism and divided powers on an ideal. -/
noncomputable abbrev crystallineOmegaD
    {A : Type u} [CommRing A] {D : Type v} [CommRing D]
    (f : A →+* D) {J : Ideal D} (γbar : DividedPowers J)
    (p : ℕ) [Fact (Nat.Prime p)] : Type v :=
  AdicCompletion (Ideal.span {(p : D)})
    (KaehlerDifferential.DeRham.dividedPowerDifferential f γbar)

/-- The relative divided-power derivation followed by the canonical map into
the p-adic completion of its differential module. -/
noncomputable def crystallineOmegaD_derivation
    {A : Type u} [CommRing A] {D : Type v} [CommRing D]
    (f : A →+* D) {J : Ideal D} (γbar : DividedPowers J)
    (p : ℕ) [Fact (Nat.Prime p)] :
    -- Local instance justification (instance diamond): f.toAlgebra selects the scalar action of the explicit ring map in the relative Derivation type.
    letI : Algebra A D := f.toAlgebra
    Derivation A D (crystallineOmegaD f γbar p) :=
  -- Local instance justification (instance diamond): f.toAlgebra fixes the same ring-map-selected scalar action for composing the relative derivation with completion.
  letI : Algebra A D := f.toAlgebra
  (AdicCompletion.of (Ideal.span {(p : D)})
    (KaehlerDifferential.DeRham.dividedPowerDifferential f γbar)).compDer
      (KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation f γbar)

namespace CrystallineOmega

open KaehlerDifferential.DeRham

/-- The functor on positive inverse-system indices that removes the first `2 * n` stages. -/
private def stageShift (n : ℕ) : OrderDual ℕ+ ⥤ OrderDual ℕ+ :=
  (OrderHom.dual
    (⟨stageOffset n, fun _ _ hij ↦ Nat.add_le_add_right hij (2 * n)⟩ : ℕ+ →o ℕ+)).toFunctor

variable {A : Type u} [CommRing A] {D : Type v} [CommRing D]
variable (f : A →+* D) {J : Ideal D} (γ : DividedPowers J) (p n : ℕ)

/-- The positive quotient-module inverse system restricted to the tail starting after `2 * n`. -/
def shiftedPositiveQuotientSystem : PNatInverseSystem (ModuleCat.{v} D) :=
  stageShift n ⋙ AdicCompletion.positiveQuotientSystem (Ideal.span {(p : D)})
    (dividedPowerDifferential f γ)

/-- The map from the full quotient-module limit to its tail limit induced by restricting the limit cone. -/
private def fullToTail :
    limit (AdicCompletion.positiveQuotientSystem (Ideal.span {(p : D)})
      (dividedPowerDifferential f γ)) ⟶ limit (shiftedPositiveQuotientSystem f γ p n) :=
  limit.lift (shiftedPositiveQuotientSystem f γ p n)
    (Cone.whisker (stageShift n)
      (limit.cone (AdicCompletion.positiveQuotientSystem (Ideal.span {(p : D)})
        (dividedPowerDifferential f γ))))

end CrystallineOmega

