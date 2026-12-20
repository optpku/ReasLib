/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived forgetting of section-module structure

This file owns the exact forgetful functor from modules over the ring of sections on an open
subset to additive groups, together with its bounded-below and unbounded derived actions.  It is
the common dependency of Cech-source and derived-sections-target comparisons.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections

/-- The canonical forgetful functor from modules over `Γ(U, 𝒪_X)` to additive groups. -/
@[stacks 0D6J "forget the section-module structure"]
abbrev forgetFunctor (X : RingedSpace.{u}) (U : Opens X.carrier) :
    ModuleCat (sectionsRingOnOpen X U) ⥤ AddCommGrpCat.{u} :=
  forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections
