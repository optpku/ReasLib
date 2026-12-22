/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.RingTheory.DividedPowers.SquaredOrigin.Algebra
public import ReasLib.RingTheory.DividedPowers.Envelope.Completion
public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import ReasLib.RingTheory.DividedPowers.DeRham.CrystallineOmega
public import ReasLib.AlgebraicGeometry.DividedPowers.Affine
public import ReasLib.AlgebraicGeometry.Crystalline.DividedPowers
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.Geometry
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.GlobalSections

/-!
# The squared origin in crystalline geometry

The squared origin is the closed subscheme of the affine plane over
`𝔽ₚ` cut out by the square of the origin ideal. This module defines its
Frobenius endomorphism by descending the `p`th-power map on the polynomial
ring to the quotient and taking spectra. It also equips the spectrum of
the `p`-adic integers with its structure map over the `p`-local integers.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DividedPowers Opposite
open AlgebraicGeometry.Scheme.Crystalline

namespace Crystalline.SquaredOrigin

/-- The spectrum of the ring of `p`-adic integers. -/
abbrev baseScheme (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of ℤ_[p])

/-- The affine scheme defined by the square of the origin ideal in two variables. -/
abbrev affineScheme (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of (coordinateRing p))

/-- The prime-local structure morphism of the spectrum of the `p`-adic integers. -/
def baseStructure (p : ℕ) [Fact p.Prime] :
    baseScheme p ⟶ Spec (CommRingCat.of (ULift.{0} (Int.LocalizationAtPrime p))) :=
  Spec.map (CommRingCat.ofHom ((PadicInt.fromLocalization p).comp
    (ULift.ringEquiv : ULift.{0} (Int.LocalizationAtPrime p) ≃+* Int.LocalizationAtPrime p).toRingHom))

/-- The geometric Frobenius of the squared origin is the spectrum of its `p`th-power map. -/
def sourceFrobenius (p : ℕ) [Fact p.Prime] : affineScheme p ⟶ affineScheme p :=
  Spec.map (CommRingCat.ofHom
    (Ideal.quotientMap (coordinateIdeal p) (frobenius (MvPolynomial Coord (ZMod p)) p)
      (fun a ha ↦ (coordinateIdeal p).pow_mem_of_mem ha p (Fact.out : p.Prime).pos)))

end Crystalline.SquaredOrigin
