/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Additive
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import stacks_project.Chap96.Lemma_96_10_1_Comparison
public import stacks_project.Chap96.Lemma_96_12_3_Pullback

/-!
# Small-étale restriction of étale modules at an object

Restriction of étale `𝒪`-modules to the small étale site of `p(y)`, and coefficient
restriction along a representing algebraic space of a slice 2-fibre product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.GroupoidsOver FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.HigherDirectImageRestriction

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver.HigherDirectImageRestriction
