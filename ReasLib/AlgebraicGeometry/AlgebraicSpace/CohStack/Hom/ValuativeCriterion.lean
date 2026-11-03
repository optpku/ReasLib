/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Representable

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ValuationRing
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.RingTheory.Valuation.Extension
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Existence part of the valuative criterion at CohStack size

A 1-morphism in `FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)`
satisfies the existence part of the valuative criterion when every solid
2-commutative valuative square admits a dominating extension of valuation rings
together with a dotted arrow of the induced outer rectangle.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open CategoryTheory.BasedFunctor
open CategoryTheory.FiberedCategoryOver.Groupoids
open scoped Bicategory
open scoped CategoryTheory.BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack.Hom

open Classifying

namespace ValuativeCommSq

variable {S : Scheme.{u}}
variable {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
variable {f : X ⟶ Y}

namespace Extension

end Extension

end ValuativeCommSq

namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence

end AlgebraicGeometry.AlgebraicSpace.CohStack.Hom
