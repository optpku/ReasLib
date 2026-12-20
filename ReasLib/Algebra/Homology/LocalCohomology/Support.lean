/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ClosedSubset.SectionsWithSupport
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying

/-!
# Global sections with support on an affine scheme

For an ideal `I` in a commutative ring `A`, `localCohomology.sectionsWithSupport`
sends a sheaf of modules on `Spec A` to its global sections supported on the
closed set `V(I)`. The construction takes the kernel of restriction to the open
complement, restricts it to `V(I)`, and takes global sections after pushing
forward to `Spec A`. The canonical identification of the global functions on
`Spec A` with `A` gives the result its `A`-module structure.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace localCohomology

/-- Global sections of module sheaves on `Spec A` supported on `V(I)`,
viewed as `A`-modules through the canonical isomorphism `A ≃ Γ(Spec A, ⊤)`. -/
noncomputable abbrev sectionsWithSupport {A : Type u} [CommRing A] (I : Ideal A) :
    (Spec (CommRingCat.of A)).Modules ⥤ ModuleCat A :=
  let X := Spec (CommRingCat.of A)
  let Z : Closeds (PrimeSpectrum A) :=
    ⟨PrimeSpectrum.zeroLocus (R := A) (I : Set A),
      PrimeSpectrum.isClosed_zeroLocus (R := A) (I : Set A)⟩
  SheafOfModules.ClosedSubset.SectionsWithSupport.functor X.ringCatSheaf Z ⋙
    SheafOfModules.ClosedSubset.pushforward X.ringCatSheaf Z ⋙
    SheafOfModules.evaluation X.ringCatSheaf (op ⊤) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

end localCohomology
