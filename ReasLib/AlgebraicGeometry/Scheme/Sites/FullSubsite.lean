/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.LowerShriek.Basic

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
