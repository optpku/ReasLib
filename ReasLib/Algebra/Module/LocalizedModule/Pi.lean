/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of Finite Products of Modules

This leaf gives the canonical comparison between the localization of a finite
product of modules and the product of their localizations.  The localization
property is supplied directly by Mathlib's `IsLocalizedModule.pi` instance.

@stack 00EK
-/

@[expose] public section

universe u v w x

namespace IsLocalizedModule

variable {R : Type u} [CommSemiring R]
variable {ι : Type w}

/-- Tag `00EK`: a finite product of arbitrary models of the same module
localization is canonically the localization of the finite product.  The
coordinatewise map is Mathlib's `LinearMap.piMap`; this declaration supplies
the comparison equivalence that is absent from the canonical API. -/
@[stacks 00EK "finite product arbitrary localized module equivalence"]
noncomputable def piEquiv
    (S : Submonoid R) {M : ι → Type v} {N : ι → Type x} [Finite ι]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M i →ₗ[R] N i) [∀ i, IsLocalizedModule S (f i)] :
    LocalizedModule S (∀ i, M i) ≃ₗ[R] ∀ i, N i :=
  IsLocalizedModule.iso S (.pi fun i ↦ f i ∘ₗ .proj i)

end IsLocalizedModule

namespace LocalizedModule

variable {R : Type u} [CommSemiring R]
variable {ι : Type w}

/-- Tag `00EK`: the coordinatewise canonical map from a product of modules to
the product of their localizations. -/
@[stacks 00EK "finite product localized module map"]
noncomputable def piMkLinearMap
    (S : Submonoid R) (M : ι → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (∀ i, M i) →ₗ[R] ∀ i, LocalizedModule S (M i) :=
  LinearMap.piMap fun i ↦ LocalizedModule.mkLinearMap S (M i)

/-- For a finite index type, `piMkLinearMap` is a localization map by
Mathlib's finite-product localization instance. -/
@[stacks 00EK "finite product localized module property"]
instance piMkLinearMap.isLocalizedModule
    (S : Submonoid R) (M : ι → Type v) [Finite ι]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    IsLocalizedModule S (piMkLinearMap S M) :=
  IsLocalizedModule.pi S fun i ↦ LocalizedModule.mkLinearMap S (M i)

/-- Tag `00EK`: localization commutes with a finite product of modules. -/
@[stacks 00EK "finite product localized module equivalence"]
noncomputable def piLinearEquiv
    (S : Submonoid R) (M : ι → Type v) [Finite ι]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    LocalizedModule S (∀ i, M i) ≃ₗ[Localization S]
      ∀ i, LocalizedModule S (M i) :=
  LinearEquiv.extendScalarsOfIsLocalization S (Localization S)
    (IsLocalizedModule.piEquiv S fun i ↦ LocalizedModule.mkLinearMap S (M i))

end LocalizedModule
