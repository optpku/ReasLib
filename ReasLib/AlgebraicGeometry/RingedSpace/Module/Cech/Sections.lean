/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.Algebra.Homology.Embedding.UpNat
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Basic
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded.Refinement
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.FullSubcategory.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.Topology.Opens.Instances
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module-valued Cech and derived sections functors

This file owns the coefficient-functor layer shared by Cech delta functors and Cech-to-derived
comparisons. It contains no comparison choices: the Cech complex, its ordinary cohomology, its
bounded-derived realization, and bounded-derived sections are all canonical functor expressions.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} (U : Opens X.carrier)
variable {ι : Type u} (cover : ι → Over U)

/-- The module-valued Cech complex of a family over an open subset, functorial in the module
sheaf. -/
@[stacks 01EQ "module Cech comparison source complex"]
abbrev complex :
    X.Modules ⥤ CochainComplex (ModuleCat (sectionsRingOnOpen X U)) ℕ :=
  SheafOfModules.forget X.ringCatSheaf ⋙
    Presheaf.complex U cover

/-- The extended integer-indexed Cech row functor on module sheaves over a ringed space. -/
abbrev extended (X : RingedSpace.{u}) (𝒰 : ι → Opens X.carrier) :
    X.Modules ⥤ CochainComplex (ModuleCat (RingedSpace.globalSectionsRing X)) ℤ :=
  complex (⊤ : Opens X.carrier)
      (fun i ↦ Over.mk (Opens.leTop (𝒰 i))) ⋙
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat (RingedSpace.globalSectionsRing X))

/-- Degree-`p` module-valued Cech cohomology, functorial in the module sheaf. -/
@[stacks 01EQ "module Cech cohomology functor"]
abbrev cohomologyFunctor (p : ℕ) :
    X.Modules ⥤ ModuleCat (sectionsRingOnOpen X U) :=
  complex U cover ⋙
    HomologicalComplex.homologyFunctor
      (ModuleCat (sectionsRingOnOpen X U)) (ComplexShape.up ℕ) p

/-- The degree-`p` module-valued Cech cohomology of a presheaf module. -/
@[stacks 01EQ "presheaf module Cech cohomology"]
abbrev presheafCohomology (F : X.PresheafModules) (p : ℕ) :
    ModuleCat (sectionsRingOnOpen X U) :=
  Presheaf.cohomology U cover F p

/-- The degree-`p` module-valued Cech cohomology of a module sheaf. -/
@[stacks 01EQ "module Cech cohomology object"]
abbrev cohomology (F : X.Modules) (p : ℕ) :
    ModuleCat (sectionsRingOnOpen X U) :=
  (cohomologyFunctor U cover p).obj F

end AlgebraicGeometry.RingedSpace.ModuleCech
