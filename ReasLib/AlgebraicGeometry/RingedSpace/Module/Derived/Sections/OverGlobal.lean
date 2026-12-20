/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Open
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections over global scalars

For an open `U ⊆ X`, this module views sections on `U` as modules over the global section ring
`Γ(X, 𝒪_X)`.  The ordinary section functor and its total right derived functor are the canonical
owners; the restriction maps and Mayer--Vietoris maps are thin natural-transformation bridges.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
  TopologicalSpace AlgebraicGeometry
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

open AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

/-- The restriction-of-scalars functor from sections on `U` to global scalars. -/
@[stacks 01BH "restriction of section scalars"]
abbrev restrictionToGlobal (X : RingedSpace.{u}) (U : Opens X.carrier) :
    ModuleCat (sectionsRingOnOpen X U) ⥤ ModuleCat (globalSectionsRing X) :=
  ModuleCat.restrictScalars (globalSectionsToOpen (RingHom.id (globalSectionsRing X)) U)

/-- Sections on `U`, regarded as modules over `Γ(X, 𝒪_X)`. -/
@[stacks 01BH "sections over global scalars"]
abbrev functor (X : RingedSpace.{u}) (U : Opens X.carrier) :
    X.Modules ⥤ ModuleCat (globalSectionsRing X) :=
  moduleSectionsEvaluationFunctor X U ⋙ restrictionToGlobal X U

/-- The ring map on sections induced by an inclusion `U ≤ V`. -/
abbrev restrictionRingHom {U V : Opens X.carrier} (hUV : U ≤ V) :
    sectionsRingOnOpen X V →+* sectionsRingOnOpen X U :=
  (X.presheaf.map (homOfLE hUV).op).hom

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

namespace AlgebraicGeometry.RingedSpace

/-! Compatibility names for the former Chapter 20 surface.  The canonical owners live in
`Module.Derived.Sections.OverGlobal`; these abbreviations keep old downstream statements
source-compatible without creating a second implementation. -/

/-- Legacy name for `Module.Derived.Sections.OverGlobal.restrictionToGlobal`. -/
abbrev moduleSectionsRestrictionToGlobalFunctor (X : RingedSpace.{u})
    (U : Opens X.carrier) :
    ModuleCat (sectionsRingOnOpen X U) ⥤ ModuleCat (globalSectionsRing X) :=
  Module.Derived.Sections.OverGlobal.restrictionToGlobal X U

/-- Legacy name for `Module.Derived.Sections.OverGlobal.functor`. -/
abbrev moduleSectionsOverGlobalFunctor (X : RingedSpace.{u}) (U : Opens X.carrier) :
    X.Modules ⥤ ModuleCat (globalSectionsRing X) :=
  Module.Derived.Sections.OverGlobal.functor X U

end AlgebraicGeometry.RingedSpace
