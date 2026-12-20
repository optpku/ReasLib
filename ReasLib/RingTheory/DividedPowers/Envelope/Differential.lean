/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Differentials of a divided-power envelope

For an envelope diagram `A → B → D`, the usual base-change map sends
`D ⊗[B] Ω_{B/A}` to the Kähler differentials of `D` over `A`. Composing with the
quotient by the divided-power differential relations gives the `D`-linear map
`DividedPowerEnvelope.differentialComparison`.
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace DividedPowerEnvelope

/-- The canonical `E.D`-linear comparison from base-changed Kähler differentials
to the divided-power differential module of an explicit envelope. -/
noncomputable def differentialComparison
    {A B : Type u} [CommRing A] [CommRing B]
    {I : Ideal A} {γ : DividedPowers I} {f : A →+* B}
    {J : Ideal B} {hIJ : Ideal.map f I ≤ J}
    (E : DividedPowerEnvelope I γ f J hIJ) :
    -- Local instance justification (noncanonical choice): the explicit ring map f selects the A-algebra structure on B required by KaehlerDifferential A B; competing ring maps need not give the same structure.
    letI : Algebra A B := f.toAlgebra
    -- Local instance justification (noncanonical choice): use the explicit map `E.toD` to define the `B`-algebra structure on `E.D`.
    letI : Algebra B E.D := E.toD.toAlgebra
    -- Local instance justification (noncanonical choice): use the composite explicit map `E.toD.comp f` to define the `A`-algebra structure on `E.D`.
    letI : Algebra A E.D := (E.toD.comp f).toAlgebra
    -- Local instance justification (defeq pin): identify the composite scalar action through `B` with the pinned `A`-algebra structure on `E.D`.
    letI : IsScalarTower A B E.D := IsScalarTower.of_algebraMap_eq' rfl
    E.D ⊗[B] KaehlerDifferential A B →ₗ[E.D]
      KaehlerDifferential.DeRham.dividedPowerDifferential
        (E.toD.comp f) E.D.dividedPowers :=
  -- Local instance justification (noncanonical choice): the explicit ring map f selects the A-algebra structure on B required by KaehlerDifferential A B; competing ring maps need not give the same structure.
  letI : Algebra A B := f.toAlgebra
  -- Local instance justification (noncanonical choice): use the explicit map `E.toD` to define the `B`-algebra structure on `E.D`.
  letI : Algebra B E.D := E.toD.toAlgebra
  -- Local instance justification (noncanonical choice): use the composite explicit map `E.toD.comp f` to define the `A`-algebra structure on `E.D`.
  letI : Algebra A E.D := (E.toD.comp f).toAlgebra
  -- Local instance justification (defeq pin): identify the composite scalar action through `B` with the pinned `A`-algebra structure on `E.D`.
  letI : IsScalarTower A B E.D := IsScalarTower.of_algebraMap_eq' rfl
  (KaehlerDifferential.DeRham.dividedPowerRelations
      (E.toD.comp f) E.D.dividedPowers).mkQ.comp
    (KaehlerDifferential.mapBaseChange A B E.D)

end DividedPowerEnvelope
