/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.RingedSite.PolynomialAugmentation
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Point

/-!
# Derived change of rings on the polynomial site

Derived extension of scalars from the polynomial structure sheaf to the constant
target ring preserves additive derived lower shriek to a point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite.Hom
open scoped CategoryTheory

noncomputable section

universe u

namespace CommAlgCat.Over.Polynomial.Site

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [hColimits : HasColimitsOfShape (Algebra.PolynomialSite A B)ᵒᵖ AddCommGrpCat.{u + 1}]

end CommAlgCat.Over.Polynomial.Site
