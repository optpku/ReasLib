/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap66.Definition_66_3_1_Separation
public import stacks_project.Chap68.Lemma_68_12_8_Decent
public import stacks_project.Chap83.Definition_83_4_1_Quotient

/-!
# Standard full subcategories for categorical quotients

Standard `ObjectProperty` cuts of `Over B` used as the ambient category `C` in
`IsCategoricalQuotientIn`: separated, quasi-separated, locally separated, and
decent algebraic spaces over `B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace ObjectProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

/-- The full subcategory of algebraic spaces over `B` that are decent. -/
def isDecent {S : Scheme.{u}} {B : AlgebraicSpace S} : ObjectProperty (Over B) :=
  fun X ↦ IsDecent X.left

/-- A morphism of algebraic spaces over a decent base `B` is a categorical quotient in
decent algebraic spaces when it is a categorical quotient in the full subcategory of
decent algebraic spaces over `B`. -/
abbrev IsCategoricalQuotientInDecent {S : Scheme.{u}} {B : AlgebraicSpace S}
    [IsDecent B] {U X : Over B} (P : PreRelation U) (φ : U ⟶ X) : Prop :=
  P.IsCategoricalQuotientIn isDecent φ

end PreRelation
end AlgebraicGeometry.AlgebraicSpace
