/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Exact
public import ReasLib.Algebra.Module.LocalizedModule.Away.Iterated.Equiv
public import ReasLib.Algebra.Module.LocalizedModule.Units

/-!
# Principal-open localization glueing

The reusable maps, iterated-localization comparisons, and exactness criteria
are owned by `LocalizedModule.Away.Cech` and
`LocalizedModule.Away.Iterated`.  This source file retains the historical
Chapter 10 names used by later entries.

@stack 00EK
-/

@[expose] public section

open LinearMap LocalizedModule

universe u v w

noncomputable section

section Compatibility

variable {R : Type u} [CommSemiring R]
variable {ι : Type w}

local notation "Away" => LocalizedModule.Away

/-- The canonical map from `M` to the family of principal localizations
`M_(f_i)`.  The reusable owner is `LocalizedModule.Away.Cech.familyMap`. -/
noncomputable abbrev awayLocalizationFamilyMap
    (M : Type v) [AddCommGroup M] [Module R M] (f : ι → R) :
    M →ₗ[R] ∀ i : ι, Away (f i) M :=
  LinearMap.pi fun i ↦ mkLinearMap (.powers (f i)) M

/-- The canonical two-step localization map `M → S⁻¹(S'⁻¹M)`. -/
noncomputable abbrev iteratedLocalizedModuleMkLinearMap
    (S S' : Submonoid R) (M : Type v) [AddCommGroup M] [Module R M] :
    M →ₗ[R] LocalizedModule S (LocalizedModule S' M) :=
  (LocalizedModule.mkLinearMap S (LocalizedModule S' M)).comp
    (LocalizedModule.mkLinearMap S' M)

/-- Reindex an away localization along an equality of its denominator. -/
noncomputable abbrev awayEqLinearEquiv
    (M : Type v) [AddCommGroup M] [Module R M] {a b : R} (h : a = b) :
    Away a M ≃ₗ[R] Away b M :=
  h.rec (LinearEquiv.refl R (Away a M))

end Compatibility

section Exactness

variable {R : Type u} [CommSemiring R]
variable {ι : Type w} [Finite ι]

end Exactness

/- Canonical owner recalls. -/
#check @LocalizedModule.Away.Cech.familyMap
#check @LocalizedModule.Away.Cech.compatibilityMap

#check @LocalizedModule.iteratedMkLinearMap

#check @LocalizedModule.Away.Iterated.denominatorEquiv
#check @LocalizedModule.Away.idLinearEquiv

#print axioms iteratedLocalizedModuleMkLinearMap
#print axioms awayEqLinearEquiv

