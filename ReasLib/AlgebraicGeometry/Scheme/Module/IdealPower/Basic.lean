/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family
public import ReasLib.AlgebraicGeometry.Scheme.Spectrum.OpenComplement

/-!
# Affine ideal-complement section primitives

Sections of tilde modules over the affine open `Spec A ∖ V(I)` and basic-open
fraction sections give the section maps used in ideal-power comparisons.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open AlgebraicGeometry PrimeSpectrum
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A : Type u} [CommRing A]

/-- The presheaf underlying the canonical sheaf associated to `AlgebraicGeometry.tilde M` on
`Spec A`. -/
abbrev tildePresheaf (M : ModuleCat A) :=
  (AlgebraicGeometry.modulesSpecToSheaf.obj
    (AlgebraicGeometry.tilde (R := CommRingCat.of A) M)).presheaf

/-- The canonical sheaf associated to `AlgebraicGeometry.tilde M` on `Spec A`. -/
noncomputable abbrev tildeSheaf (M : ModuleCat A) :
    TopCat.Sheaf (ModuleCat A) (Spec (.of A)) :=
  AlgebraicGeometry.modulesSpecToSheaf.obj
    (AlgebraicGeometry.tilde (R := CommRingCat.of A) M)

/-- The open complement `Spec A ∖ V(I)`. -/
abbrev idealComplementOpens (I : Ideal A) : (Spec (.of A)).Opens :=
  Scheme.idealComplementOpens I

/-- The `A`-module of sections of `tilde M` on `Spec A ∖ V(I)`. -/
noncomputable abbrev idealComplementTildeSections (I : Ideal A) (M : ModuleCat A) :
    ModuleCat A :=
  (tildePresheaf M).obj (Opposite.op (idealComplementOpens I))

/-- The raw map on complement sections induced by a module morphism. -/
noncomputable def idealComplementTildeSectionsMapRaw (I : Ideal A)
    {M N : ModuleCat A} (f : M ⟶ N) :
    idealComplementTildeSections I M ⟶ idealComplementTildeSections I N :=
  (AlgebraicGeometry.modulesSpecToSheaf.map (AlgebraicGeometry.tilde.map f)).hom.app
    (Opposite.op (idealComplementOpens I))

/-- The standard localization-to-basic-open equivalence before specializing a raw ring carrier. -/
noncomputable abbrev tildeBasicOpenIsoOfCommRingCat {R : CommRingCat.{u}}
    (M : ModuleCat R) (f : R) :
    LocalizedModule.Away f M ≃ₗ[R]
      ((AlgebraicGeometry.modulesSpecToSheaf.obj (AlgebraicGeometry.tilde M)).presheaf.obj
        (Opposite.op (PrimeSpectrum.basicOpen f)) : Type u) :=
  IsLocalizedModule.iso (.powers f) (AlgebraicGeometry.tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom

/-- The standard localization-to-basic-open equivalence for a tilde module. -/
noncomputable abbrev tildeBasicOpenIso (M : ModuleCat A) (f : A) :
    LocalizedModule.Away f M ≃ₗ[A]
      ((tildePresheaf M).obj (Opposite.op (PrimeSpectrum.basicOpen f)) : Type u) :=
  tildeBasicOpenIsoOfCommRingCat (R := CommRingCat.of A) M f

/-- The section on `D(f)` represented by the fraction `x / f^n` in `tilde M`. -/
noncomputable def tildeBasicOpenPowerSection (M : ModuleCat A) (f : A) (n : ℕ) (x : M) :
    ((tildePresheaf M).obj (Opposite.op (PrimeSpectrum.basicOpen f)) : Type u) :=
  tildeBasicOpenIso M f
    (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap (Submonoid.powers f) M) x
      (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f))

end AlgebraicGeometry.Scheme.Modules
