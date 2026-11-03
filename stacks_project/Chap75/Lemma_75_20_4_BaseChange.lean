/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
public import stacks_project.Chap67.Definition_67_4_2_Separation
public import stacks_project.Chap67.Definition_67_8_2_QuasiCompact
public import stacks_project.Chap70.Lemma_70_5_6_GlobalSections
public import stacks_project.Chap75.Definition_75_20_2_TorIndependence
public import stacks_project.Chap75.Definition_75_5_1_DerivedQCoh
public import stacks_project.Chap75.Lemma_75_26_4_Pullback
public import stacks_project.Chap81.Lemma_81_10_5_Adjunction

/-!
# Tor-independent derived base change on algebraic spaces

A commutative square of algebraic spaces induces the unbounded derived mate
`Lg^* Rf_* ⟶ Rf'_* L(g')^*`. When the square is cartesian, `f` is quasi-compact
and quasi-separated, and `X` and `Y'` are Tor independent over `Y`, every
component of this mate on `D_QCoh(𝒪_X)` is an isomorphism.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange

end AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange

namespace AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange

end AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange

