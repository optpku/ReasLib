/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Standard

/-!
# Prerequisites for support of étale sheaves of modules

This module re-exports associated module constructions on the standard
scheme sites, including the small étale site. It also collects presheaf
submodules, the abelian category of sheaves of modules, restriction of
schemes to open subsets, and right derived functors.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Module.Support

variable {X : Scheme.{u}}

variable [HasSheafify (SmallStandardTopology.etale.topology X) AddCommGrpCat.{u}]
  [(SmallStandardTopology.etale.topology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.Etale.Module.Support
