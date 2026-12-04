/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.ChernClass
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.UnderlyingComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Existence
public import ReasLib.Algebra.Homology.Embedding.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Derived realization of logarithmic forms

This module brings together the logarithmic Chern class interface and the
cup product induced by wedge multiplication in relative de Rham cohomology.
It also imports localization of coefficient complexes and the comparison
between derived global sections of modules and of their underlying additive
sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LogarithmicForms

variable {X S : Scheme.{u}}

-- Local instance justification (defeq pin): the comparison is built in the coefficient-module derived-category presentation used by de Rham cohomology.

-- Local instance justification (defeq pin): the module-valued and additive global-sections models use their named canonical additive and total-derived structures.

end AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
