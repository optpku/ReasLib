/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Principal-Open Cech Complex of a Module

This leaf owns the explicit first two maps of the Cech complex associated to
a family of principal opens.  Mathlib supplies the local-to-global exactness
criterion; the family and overlap maps here are the reusable concrete
interface needed by affine descent arguments.
-/

@[expose] public section

universe u v w z

namespace LocalizedModule.Away.Cech

variable {R : Type u} [CommSemiring R]
variable {ι : Type w}

/-- The canonical map from a module to the family of its principal-open localizations. -/
@[stacks 00EK "principal-open Cech family map"]
noncomputable def familyMap (M : Type v) [AddCommMonoid M] [Module R M] (f : ι → R) :
    M →ₗ[R] ∀ i : ι, LocalizedModule.Away (f i) M :=
  LinearMap.pi fun i ↦ LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M

/-- Restriction from the principal open `D(a)` to the intersection
`D(a * b)`. -/
@[stacks 00EK "principal-open overlap left restriction"]
noncomputable def restrictionLeft
    (M : Type v) [AddCommMonoid M] [Module R M] (a b : R) :
    LocalizedModule.Away a M →ₗ[R] LocalizedModule.Away (a * b) M :=
  LocalizedModule.Away.mapOfDvd a (a * b) (dvd_mul_right a b)

/-- Restriction from the principal open `D(b)` to the intersection
`D(a * b)`. -/
@[stacks 00EK "principal-open overlap right restriction"]
noncomputable def restrictionRight
    (M : Type v) [AddCommMonoid M] [Module R M] (a b : R) :
    LocalizedModule.Away b M →ₗ[R] LocalizedModule.Away (a * b) M :=
  LocalizedModule.Away.mapOfDvd b (a * b) (dvd_mul_left b a)

/-- The first Cech differential for a family of principal-open localizations. Its `(i, j)`
component is the difference of the two restrictions to `D(f i * f j)`. -/
@[stacks 00EK "principal-open Cech compatibility map"]
noncomputable def compatibilityMap
    (M : Type v) [AddCommGroup M] [Module R M] (f : ι → R) :
    (∀ i : ι, LocalizedModule.Away (f i) M) →ₗ[R]
      ∀ i : ι, ∀ j : ι, LocalizedModule.Away (f i * f j) M :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    (restrictionLeft M (f i) (f j)).comp (LinearMap.proj i) -
      (restrictionRight M (f i) (f j)).comp (LinearMap.proj j)

/-- A linear map of modules induces the coordinatewise map on their families of principal-open
localizations. -/
@[stacks 00EK "principal-open Cech family map functoriality"]
noncomputable def mapFamily
    {M : Type v} {N : Type z} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : ι → R) (g : M →ₗ[R] N) :
    (∀ i : ι, LocalizedModule.Away (f i) M) →ₗ[R]
      ∀ i : ι, LocalizedModule.Away (f i) N :=
  LinearMap.piMap fun i ↦ LocalizedModule.Away.map (f i) g

/-- A linear map of modules induces the coordinatewise map on the pairwise overlaps of a
principal-open family. -/
@[stacks 00EK "principal-open Cech overlap map functoriality"]
noncomputable def overlapMap
    {M : Type v} {N : Type z} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : ι → R) (g : M →ₗ[R] N) :
    (∀ i : ι, ∀ j : ι, LocalizedModule.Away (f i * f j) M) →ₗ[R]
      ∀ i : ι, ∀ j : ι, LocalizedModule.Away (f i * f j) N :=
  LinearMap.piMap fun i ↦ LinearMap.piMap fun j ↦
    LocalizedModule.Away.map (f i * f j) g

end LocalizedModule.Away.Cech
