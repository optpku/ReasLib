/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.CategoryTheory.Sites.AbelianSheaf

/-!
# Inclusions of full subcategories of schemes over a base

Given two properties of schemes over a fixed base, an implication from the
first property to the second induces an inclusion of the corresponding full
subcategories. This module records that the inclusion is fully faithful, so
it induces a bijection on morphisms between any two objects of the smaller
subcategory.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.StandardTopology

/-- The inclusion of nested full subcategories is fully faithful. -/
def fullSubsiteInclusionFullyFaithful {X : Scheme.{u}}
    {P₁ P₂ : ObjectProperty (Over X)} (hP : P₁ ≤ P₂) :
    (P₁.ιOfLE hP).FullyFaithful :=
  CategoryTheory.ObjectProperty.fullyFaithfulιOfLE hP

section Nested

variable (τ : StandardTopology) (X : Scheme.{u})
variable (P₁ P₂ : ObjectProperty (Over X))  

end Nested

end AlgebraicGeometry.StandardTopology
