/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Cech
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.OpenImmersion

/-!
# Local cohomology supported on an ideal's zero locus

For an ideal `I` in a commutative ring `A`, `supportedCohomology` takes an
`A`-module `M` and an integer degree `n`. It places `M` in degree zero,
applies the supplied derived local cohomology functor with values in
`IdealPowerTorsion I`, and takes degree-`n` homology of the underlying derived
object. The resulting `A`-module is local cohomology supported on the zero
locus of `I` in `Spec A`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IdealComplement

variable {A : Type u} [CommRing A]

end AlgebraicGeometry.Scheme.Modules.IdealComplement

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

/-- The degree-`n` local cohomology module supported on the zero locus of an ideal. -/
noncomputable abbrev supportedCohomology (I : Ideal A)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (M : ModuleCat A) (n : ℤ) : ModuleCat A :=
  (DerivedCategory.homologyFunctor (ModuleCat A) n).obj
    (RΓ.obj (ModuleCat.single0 M)).obj

end CategoryTheory.DerivedCategory.LocalCohomology

namespace AlgebraicGeometry.Scheme.Modules.IdealComplement

variable {A : Type u} [CommRing A]

end AlgebraicGeometry.Scheme.Modules.IdealComplement
