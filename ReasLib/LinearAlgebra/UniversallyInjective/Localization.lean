/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.LinearAlgebra.UniversallyInjective.Localization.Relative
public import ReasLib.RingTheory.Localization.Map

/-!
# Localization of universally injective linear maps

This file records the stability and comparison statements for tensor-stable injectivity under
localization and restriction of scalars.

@stack 05CM
-/

@[expose] public section

universe u v w x z

namespace LinearMap.UniversallyInjective.Localization

variable {A : Type u} [CommRing A]
variable {B : Type v} [CommRing B] [Algebra A B]
variable {S : Submonoid A} {S' : Submonoid B}

variable {M : Type w} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
variable {M' : Type x} [AddCommGroup M'] [Module A M'] [Module B M'] [IsScalarTower A B M']

/-- The universally injective predicate for the localized map, with the selected algebra map
`Localization.mapAlgebra` and its canonical restricted module structures in scope. -/
@[stacks 05CM "localized universally injective map predicate"]
noncomputable def mapOverLocalization
    [Fact (S ≤ S'.comap (algebraMap A B))] (f : M →ₗ[B] M') : Prop :=
  -- Local instance justification (instance diamond): `Localization.mapAlgebra` is deliberately a
  -- named construction in Mathlib; the module and tower structures below are its restrictions.
  letI : Algebra (Localization S) (Localization S') := Localization.mapAlgebra Fact.out
  letI : Module (Localization S) (LocalizedModule S' M) :=
    Module.restrictScalars (Localization S) (Localization S') (LocalizedModule S' M)
  letI : Module (Localization S) (LocalizedModule S' M') :=
    Module.restrictScalars (Localization S) (Localization S') (LocalizedModule S' M')
  letI : IsScalarTower (Localization S) (Localization S') (LocalizedModule S' M) :=
    IsScalarTower.restrictScalars (Localization S) (Localization S') (LocalizedModule S' M)
  letI : IsScalarTower (Localization S) (Localization S') (LocalizedModule S' M') :=
    IsScalarTower.restrictScalars (Localization S) (Localization S') (LocalizedModule S' M')
  UniversallyInjective.{u, max v w, max v x, z}
    ((LocalizedModule.map S' f).restrictScalars (Localization S))

section

variable [Fact (S ≤ S'.comap (algebraMap A B))]

variable {N : Type w} [AddCommGroup N] [Module (Localization S') N]
variable {N' : Type x} [AddCommGroup N'] [Module (Localization S') N']

/-- Universal injectivity over the base localization for a map of `Localization S'`-modules.

The selected map algebra and the derived restricted module/tower structures are kept inside the
predicate, so callers can use one semantic object instead of rebuilding them locally. -/
@[stacks 05CM "base-localized universally injective map predicate"]
noncomputable def overLocalization (f : N →ₗ[Localization S'] N') : Prop :=
  -- Local instance justification (instance diamond): the named map algebra is canonical for this
  -- predicate, but registering all localization towers globally would introduce diamonds.
  letI : Algebra (Localization S) (Localization S') := Localization.mapAlgebra Fact.out
  LinearMap.UniversallyInjective.overBase.{u, v, w, x, z}
    (R := Localization S) (A := Localization S') f

end

end LinearMap.UniversallyInjective.Localization
