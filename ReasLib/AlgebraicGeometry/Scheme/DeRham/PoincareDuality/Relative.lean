/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.Algebra.Homology.Embedding.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DeRham
public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.TermwiseFlat
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Coefficients
public import ReasLib.CategoryTheory.Functor.Derived.TensorComparison
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal.Cochain
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Monoidal
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.InternalHom
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.Algebra.Category.Grp.Presheaf.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The structure module for relative de Rham duality

For a scheme `S`, `structureModule S` is the structure sheaf on the
coefficient site associated to the identity of `S`, viewed as a module
over itself. It is the tensor unit for modules on that site.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape RingedSite.Hom TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

-- Local instance justification (defeq pin): moduleCat_hasDerivedCategory and SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory align DerivedCategory.singleFunctor, homologyFunctor, and canonical tensor symmetry with the coefficient-site presentation used by DerivedPushforward.derivedComplex and CanonicalTensor.tensor.

namespace AlgebraicGeometry.Scheme.DeRham.PoincareDuality

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The structure sheaf of the identity coefficient site, regarded as a module over itself. -/
noncomputable abbrev structureModule (S : Scheme.{u}) :=
  SheafOfModules.RingedSite.unitModule (Opens.grothendieckTopology S)
    (RingedSpace.DeRham.coefficients (𝟙 S : S ⟶ S).toLRSHom.toShHom)

section UnitAction

end UnitAction

end AlgebraicGeometry.Scheme.DeRham.PoincareDuality

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
variable [CompactSpace S] [QuasiSeparatedSpace S] [IsProper f] [Smooth f]
variable [Scheme.Hom.RelativeDimension f n]

end AlgebraicGeometry.Scheme.DeRham
