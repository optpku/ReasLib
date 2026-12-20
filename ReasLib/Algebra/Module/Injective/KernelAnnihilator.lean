/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.Algebra.Module.Injective.Hull
public import ReasLib.RingTheory.LocalRing.ResidueField.Surjective

/-!
# The kernel annihilator of a surjective ring map

For a surjection `f : R →+* S` of commutative rings and an `R`-module `E`,
`RingHom.kernelAnnihilator` bundles the submodule of elements of `E` killed by
every element of `ker f` as an `S`-module. The scalar action comes from the
identification of `R ⧸ ker f` with `S`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The `S`-module of elements of an `R`-module annihilated by the kernel of a
surjection `f : R →+* S`. -/
noncomputable def kernelAnnihilator (f : R →+* S) (hf : Function.Surjective f)
    (E : Type w) [AddCommGroup E] [Module R E] : ModuleCat.{w} S :=
  (ModuleCat.restrictScalars
    (RingHom.quotientKerEquivOfSurjective hf).symm).obj
      (ModuleCat.of (R ⧸ RingHom.ker f)
        (Submodule.torsionBySet R E (RingHom.ker f)))

namespace KernelAnnihilator

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  (f : R →+* S) (hf : Function.Surjective f)
  (E : Type w) [AddCommGroup E] [Module R E]

end KernelAnnihilator

end RingHom

namespace LinearMap

variable {R : Type u} {S : Type v} {E : Type w}
  [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [AddCommGroup E] [Module R E]

end LinearMap

namespace LinearMap.IsInjectiveHull

variable {R : Type u} {S : Type v} {E : Type w}
  [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [AddCommGroup E] [Module R E] [Module.Injective R E]

end LinearMap.IsInjectiveHull
