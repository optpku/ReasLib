/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Covering
public import ReasLib.CategoryTheory.Sites.Topos.Retraction
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Change of universe for chosen small pro-étale sites

A scheme-compatible inclusion of chosen presentations induces a retraction of
small pro-étale topoi and canonical comparisons of abelian sheaf cohomology.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Functor
open scoped MorphismOfTopoiIn

noncomputable section

universe u v w

namespace AlgebraicGeometry.ChosenBigProetaleSite

end AlgebraicGeometry.ChosenBigProetaleSite
