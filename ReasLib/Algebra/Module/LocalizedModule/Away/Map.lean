/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction Maps Between Principal Module Localizations

This leaf owns the canonical module map induced by a divisibility relation
between principal denominators.  It is expressed through Mathlib's
localization ring map and tensor-product model, so it does not require a
chosen localization instance on the target module.
-/

@[expose] public section

universe u v w

namespace LocalizedModule.Away

variable {R : Type u} [CommSemiring R]

/- The unit criterion is the intrinsic algebraic form of an inclusion of
principal opens.  Divisibility is only one convenient sufficient condition. -/
/-- If the image of `a` is a unit in `R_b`, restriction along the corresponding
inclusion of principal opens maps `M_a` to `M_b`. -/
@[stacks 00EK "principal localized module restriction by a unit criterion"]
noncomputable def mapOfIsUnit
    {M : Type v} [AddCommMonoid M] [Module R M]
    (a b : R) (h : IsUnit (algebraMap R (Localization.Away b) a)) :
    LocalizedModule.Away a M →ₗ[R] LocalizedModule.Away b M :=
  ((LocalizedModule.equivTensorProduct (Submonoid.powers b) M).symm.toLinearMap.restrictScalars R) ∘ₗ
    (TensorProduct.map
      (IsLocalization.Away.liftAlgHom
        (A := R) (S := Localization.Away a) (P := Localization.Away b)
        (f := Algebra.ofId R (Localization.Away b)) a h).toLinearMap
      (LinearMap.id)) ∘ₗ
      ((LocalizedModule.equivTensorProduct (Submonoid.powers a) M).toLinearMap.restrictScalars R)

/-- If `a ∣ b`, restriction along `D(b) ≤ D(a)` maps the
localization of `M` away from `a` to the localization away from `b`. -/
@[stacks 00EK "principal localized module restriction"]
noncomputable def mapOfDvd
    {M : Type v} [AddCommMonoid M] [Module R M]
  (a b : R) (h : a ∣ b) :
    LocalizedModule.Away a M →ₗ[R] LocalizedModule.Away b M :=
  mapOfIsUnit a b (IsLocalization.Away.isUnit_of_dvd b h)

/-- The canonical map from the principal localization of a module
away from an element of `S` to its localization at all of `S`. -/
@[stacks 00CR "principal localized module to total localization"]
noncomputable def toLocalizedModule
    {M : Type v} [AddCommMonoid M] [Module R M]
    (S : Submonoid R) (s : S) :
    LocalizedModule.Away (s : R) M →ₗ[R] LocalizedModule S M :=
  LocalizedModule.liftOfLE (Submonoid.powers (s : R)) S
    (Submonoid.powers_le.2 s.2)

/-- The base-ring-linear view of the map induced between two
modules localized away from the same element.  The stronger
`Localization.Away r`-linear map is `LocalizedModule.map (Submonoid.powers r) g`. -/
@[stacks 051T "principal localized linear map"]
noncomputable def map
    {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (r : R) (g : M →ₗ[R] N) :
    LocalizedModule.Away r M →ₗ[R] LocalizedModule.Away r N :=
  (LocalizedModule.map (Submonoid.powers r) g).restrictScalars R

end LocalizedModule.Away
