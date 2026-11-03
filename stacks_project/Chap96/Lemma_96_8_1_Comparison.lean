/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.RingedSite.Topos
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Morphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.RepresentableRingedSite
public import stacks_project.Chap96.Lemma_96_8_1_RingedSite

/-!
# Comparison of associated ringed sites with big scheme sites

A representing equivalence `𝒳 ≌ slice X` and the iterated-slice identification
`Over X ≃ Over X.left` induce a canonical morphism of ringed sites
`(𝒳_τ, 𝒪_𝒳) ⟶ ((Sch/X.left)_τ, 𝒪)`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
