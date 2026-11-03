/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Derived.CohomologyComparison
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import stacks_project.Chap66.Lemma_66_18_12_Pushforward
public import stacks_project.Chap66.Lemma_66_29_2_Pullback
public import stacks_project.Chap69.Lemma_69_6_3_DerivedSections
public import stacks_project.Chap84.Lemma_84_5_2_Relocalization
public import stacks_project.Chap84.Lemma_84_5_4_Ringed
public import stacks_project.Chap84.Lemma_84_5_5_SmallToBig

/-!
# Derived comparison of big and small étale cohomology of algebraic spaces

Étale cohomology on `(Spaces/X)_étale` agrees with small-site cohomology after
`π_X⁻¹`, `Lπ_X^*`, `f_small⁻¹`, `Lf_small^*`, `i_f⁻¹`, and `i_f^*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale
open StacksProject.Chap84.Lemma_84_5_4_Ringed
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open RingedSite.Hom
open RingedSite.Hom.ModuleSections.Underlying
open RingedSite.Cocontinuous
open CategoryTheory.Functor.RightDerived

noncomputable section

universe u

namespace StacksProject.Chap84.Lemma_84_5_4_Comparison

variable {S : Scheme.{u}}

namespace Derived

variable {S : Scheme.{u}}

end Derived

end StacksProject.Chap84.Lemma_84_5_4_Comparison
