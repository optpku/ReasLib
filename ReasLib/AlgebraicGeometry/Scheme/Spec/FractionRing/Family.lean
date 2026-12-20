/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.Scheme.Spec.FractionRing
public import ReasLib.RingTheory.Localization.FractionRing.SubringFamily

/-!
# Spectra of finite families of fraction subrings

This leaf adds the scheme-facing maps and covering conclusions for a finite
family of subrings with a common fraction field.  The underlying
intersection and tensor maps remain in the RingTheory owner.
-/

@[expose] public section

open AlgebraicGeometry

universe u v

namespace FractionRing.SubringFamily

variable {K : Type u} [Field K]
variable {ι : Type v}

/-- The affine morphism from the spectrum of a component to the spectrum of the family
intersection. -/
noncomputable def specComponent (A : ι → Subring K) (i : ι) :
    Spec (CommRingCat.of (A i)) ⟶ Spec (CommRingCat.of (intersection A)) :=
  Spec.map (CommRingCat.ofHom (toComponent A i))

/-- The map on prime spectra induced by the inclusion from the family intersection into a
component. -/
def primeComponent (A : ι → Subring K) (i : ι) :
    PrimeSpectrum (A i) → PrimeSpectrum (intersection A) :=
  PrimeSpectrum.comap (toComponent A i)

end FractionRing.SubringFamily
