/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.DividedPowers.Scheme
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers

/-!
# Divided-power relative differentials

The divided-power quotient of relative differentials and its affine section API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open KaehlerDifferential.DeRham
open scoped AlgebraicGeometry RelativeDerivation

universe u

noncomputable section

/-- A sheaf derivation is divided-power compatible when it satisfies the divided-power relation
on every affine section of the divided-power scheme. -/
def DividedPowerScheme.RelativeDifferentials.IsDividedPower
    (T : DividedPowerScheme.{u}) (S : Scheme.{u}) (f : T.scheme ⟶ S)
    {M : T.scheme.Modules} (D : RingedSpace.Hom.derivations f.toShHom M) : Prop :=
  ∀ (W : T.scheme.affineOpens) (n : ℕ+) {x : Γ(T.scheme, W.1)},
    x ∈ T.ideal.ideal W →
      D.d ((T.dividedPowers W).dpow (n : ℕ) x) =
        @SMul.smul (T.scheme.ringCatSheaf.obj.obj (op W.1)) (M.val.obj (op W.1)) inferInstance
          ((T.dividedPowers W).dpow ((n : ℕ) - 1) x) (D.d (X := op W.1) x)

/-- A divided-power-compatible relative derivation with values in a module sheaf on the source. -/
structure DividedPowerScheme.RelativeDifferentials.Derivation
    (T : DividedPowerScheme.{u}) (S : Scheme.{u}) (f : T.scheme ⟶ S)
    (M : T.scheme.Modules) where
  /-- The underlying relative derivation. -/
  toDerivation : RingedSpace.Hom.derivations f.toShHom M
  /-- The divided-power relation on affine sections. -/
  isDividedPower : DividedPowerScheme.RelativeDifferentials.IsDividedPower T S f toDerivation

/-- Construct a bundled divided-power-compatible relative derivation from its underlying
derivation and compatibility proof. -/
def DividedPowerScheme.RelativeDifferentials.Derivation.of
    (T : DividedPowerScheme.{u}) (S : Scheme.{u}) (f : T.scheme ⟶ S)
    (M : T.scheme.Modules)
    (toDerivation : RingedSpace.Hom.derivations f.toShHom M)
    (isDividedPower :
      DividedPowerScheme.RelativeDifferentials.IsDividedPower T S f toDerivation) :
    DividedPowerScheme.RelativeDifferentials.Derivation T S f M :=
  { toDerivation, isDividedPower }

/-- The module sheaf and quotient map representing divided-power relative differentials. -/
structure DividedPowerScheme.RelativeDifferentials
    (T : DividedPowerScheme.{u}) (S : Scheme.{u}) (f : T.scheme ⟶ S) where
  /-- The module sheaf of divided-power relative differentials. -/
  module : T.scheme.Modules
  /-- The quotient morphism from the ordinary relative differential sheaf. -/
  quotient : Ω[f.toShHom] ⟶ module
  /-- The quotient map induces a divided-power-compatible relative derivation. -/
  quotient_isDividedPower :
    DividedPowerScheme.RelativeDifferentials.IsDividedPower T S f
      ((d[f.toShHom]).postcomp quotient.val)
  /-- The quotient satisfies the universal factorization property for divided-power derivations. -/
  universal :
    ∀ (M : T.scheme.Modules)
      (D : DividedPowerScheme.RelativeDifferentials.Derivation T S f M),
      ∃! q : module ⟶ M,
        (d[f.toShHom]).postcomp (quotient ≫ q).val = D.toDerivation

/-- Construct a divided-power relative differential module from its quotient data. -/
def DividedPowerScheme.RelativeDifferentials.of
    (T : DividedPowerScheme.{u}) (S : Scheme.{u}) (f : T.scheme ⟶ S)
    (module : T.scheme.Modules) (quotient : Ω[f.toShHom] ⟶ module)
    (quotient_isDividedPower :
      DividedPowerScheme.RelativeDifferentials.IsDividedPower T S f
        ((d[f.toShHom]).postcomp quotient.val))
    (universal :
      ∀ (M : T.scheme.Modules)
        (D : DividedPowerScheme.RelativeDifferentials.Derivation T S f M),
        ∃! q : module ⟶ M,
          (d[f.toShHom]).postcomp (quotient ≫ q).val = D.toDerivation) :
    DividedPowerScheme.RelativeDifferentials T S f :=
  { module, quotient, quotient_isDividedPower, universal }

/-- The component of the divided-power differential quotient on an open of the source. -/
def DividedPowerScheme.RelativeDifferentials.quotientApp
    {T : DividedPowerScheme.{u}} {S : Scheme.{u}} {f : T.scheme ⟶ S}
    (D : DividedPowerScheme.RelativeDifferentials T S f)
    (U : Opens T.scheme) :
    Γ(Ω[f.toShHom], U) → Γ(D.module, U) :=
  PresheafOfModules.Hom.app D.quotient.val (op U)

end

end
