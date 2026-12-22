/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weakly associated points on affine opens

Weak association for the sections of a quasicoherent scheme module over an
affine open agrees with weak association at the corresponding point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u v w z

/-- Torsion ideals commute with a localization map on a localized module. -/
private theorem torsionOf_localizedMap
    {R : Type u} {A : Type v} {M : Type w} {N : Type z}
    [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (S : Submonoid R) [IsLocalization S A]
    (f : M →ₗ[R] N) [IsLocalizedModule S f] (m : M) :
    Ideal.torsionOf A N (f m) =
      (Ideal.torsionOf R M m).map (algebraMap R A) := by
  ext a
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective S a
  rw [Ideal.mem_torsionOf_iff,
    IsLocalization.mk'_mem_map_algebraMap_iff]
  rw [← IsLocalizedModule.mk'_one S f m,
    IsLocalizedModule.mk'_smul_mk' A f,
    IsLocalizedModule.mk'_eq_zero']
  simp only [Ideal.mem_torsionOf_iff, Subtype.exists, exists_prop,
    Submonoid.smul_def, smul_smul]

/-- Weak association at a prime is equivalent to weak association at the maximal ideal after
localizing both the ring and the module at that prime. -/
private theorem isWeaklyAssociatedToModule_iff_maximalIdeal_of_isLocalizedModule
    {R : Type u} {A : Type v} {M : Type w} {N : Type z}
    [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime A p] [IsLocalRing A]
    (f : M →ₗ[R] N) [IsLocalizedModule p.primeCompl f] :
    Ideal.IsWeaklyAssociatedToModule R M p ↔
      Ideal.IsWeaklyAssociatedToModule A N (IsLocalRing.maximalIdeal A) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨f m, ?_⟩
    rw [torsionOf_localizedMap p.primeCompl f m,
      IsLocalization.minimalPrimes_map p.primeCompl A]
    simpa only [Set.mem_preimage,
      IsLocalization.AtPrime.under_maximalIdeal A p] using hm
  · rintro ⟨n, hn⟩
    obtain ⟨⟨m, s⟩, rfl⟩ :=
      IsLocalizedModule.mk'_surjective p.primeCompl f n
    refine ⟨m, ?_⟩
    have htorsion :
        Ideal.torsionOf A N (IsLocalizedModule.mk' f m s) =
          Ideal.torsionOf A N (f m) := by
      ext a
      simp only [Ideal.mem_torsionOf_iff]
      constructor
      · intro ha
        calc
          a • f m = a • (s.1 • IsLocalizedModule.mk' f m s) := by
            exact congrArg (a • ·) (IsLocalizedModule.mk'_cancel' f m s).symm
          _ = s.1 • (a • IsLocalizedModule.mk' f m s) := smul_comm _ _ _
          _ = 0 := by rw [ha, smul_zero]
      · intro ha
        apply (IsLocalizedModule.smul_injective f s)
        calc
          s.1 • (a • IsLocalizedModule.mk' f m s) =
              a • (s.1 • IsLocalizedModule.mk' f m s) := smul_comm _ _ _
          _ = a • f m :=
            congrArg (a • ·) (IsLocalizedModule.mk'_cancel' f m s)
          _ = 0 := ha
          _ = s.1 • 0 := (smul_zero _).symm
    change IsLocalRing.maximalIdeal A ∈
      (Ideal.torsionOf A N (IsLocalizedModule.mk' f m s)).minimalPrimes at hn
    rw [htorsion, torsionOf_localizedMap p.primeCompl f m,
      IsLocalization.minimalPrimes_map p.primeCompl A] at hn
    simpa only [Set.mem_preimage,
      IsLocalization.AtPrime.under_maximalIdeal A p] using hn

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (ℱ : X.Modules) [ℱ.IsQuasicoherent]

end AlgebraicGeometry.Scheme.Modules
