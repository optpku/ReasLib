/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.AlgebraicGeometry.Polarized.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.Thickening
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

/-!
# Polarized families over pushouts of schemes

Restriction of polarized families around a pushout square gives a comparison
functor to the categorical pullback of the fibre categories. This functor is an
equivalence when the top horizontal morphism is a thickening and the left
vertical morphism is affine.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.Functor
open scoped CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.Polarized

variable {T T' S S' : Scheme.{u}}

end AlgebraicGeometry.Polarized
