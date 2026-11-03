/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects
public import ReasLib.CategoryTheory.Fibered.Fiber.Restriction

/-!
# Limit-preserving categories fibred in groupoids

A category fibred in groupoids over `(Sch/S)_fppf` is limit preserving when every directed
inverse limit of affine schemes over `S` induces an equivalence of fibre categories, encoded
operationally by descent of fibre objects up to isomorphism and by colimits of fibre Hom-types.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits TypeCat
open CategoryTheory.Functor
open CategoryTheory.Functor.Fiber
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom.LimitPreservingOnObjects
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids

variable {S : Scheme.{u}}

namespace LimitPreserving

end LimitPreserving

end AlgebraicGeometry.Groupoids
