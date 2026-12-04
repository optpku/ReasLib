/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Ingredients for boundary maps in scheme cohomology

This module re-exports global sections, the module structure on scheme
cohomology, stalkwise exactness, and derived-category Ext classes. A short
exact sequence of sheaves can be checked on stalks and gives rise to
connecting maps between successive cohomological degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
