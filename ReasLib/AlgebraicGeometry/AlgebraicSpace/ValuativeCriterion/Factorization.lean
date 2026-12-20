/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion

/-!
# Valuative squares of algebraic spaces with factored generic arrows

This module packages valuative squares whose generic arrow is equipped with a
factorization through a fixed morphism of algebraic spaces, together with the
restricted uniqueness and existence predicates used by the refined valuative
criterion for universal closedness.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A valuative commutative square for `f` whose generic arrow factors through
`h`. -/
structure ValuativeCommSqFactorsThrough {S : Scheme.{u}} {U X Y : AlgebraicSpace S}
    (h : U ⟶ X) (f : X ⟶ Y) where
  /-- The underlying valuative commutative square over `f`. -/
  sq : ValuativeCommSq f
  /-- A chosen factorization of the generic arrow through `h`. -/
  genericToSource : ofOver sq.specK ⟶ U
  /-- The chosen generic factorization composes to the generic arrow of `sq`. -/
  fac : genericToSource ≫ h = sq.i₁

namespace ValuativeCommSqFactorsThrough

/-- Equip a valuative commutative square with a chosen factorization of its
generic arrow through `h`. -/
def of {S : Scheme.{u}} {U X Y : AlgebraicSpace S} {h : U ⟶ X} {f : X ⟶ Y}
    (sq : ValuativeCommSq f) (genericToSource : ofOver sq.specK ⟶ U)
    (fac : genericToSource ≫ h = sq.i₁) : ValuativeCommSqFactorsThrough h f where
  sq := sq
  genericToSource := genericToSource
  fac := fac

/-- The underlying commutative square of a factored valuative square. -/
abbrev commSq {S : Scheme.{u}} {U X Y : AlgebraicSpace S} {h : U ⟶ X} {f : X ⟶ Y}
    (sq : ValuativeCommSqFactorsThrough h f) :=
  sq.sq.commSq

end ValuativeCommSqFactorsThrough

namespace ValuativeCriterion.Along

/-- Every valuative square whose generic arrow factors through `h` has at most
one dotted lift `Spec(A) ⟶ X`. -/
def Uniqueness {S : Scheme.{u}} {U X Y : AlgebraicSpace S} (h : U ⟶ X)
    (f : X ⟶ Y) : Prop :=
  ∀ sq : ValuativeCommSqFactorsThrough h f, Subsingleton sq.commSq.LiftStruct

/-- Every valuative square whose generic arrow factors through `h` admits a
dominating valuation-ring extension together with a lift of the extended
square. -/
def Existence {S : Scheme.{u}} {U X Y : AlgebraicSpace S} (h : U ⟶ X)
    (f : X ⟶ Y) : Prop :=
  ∀ sq : ValuativeCommSqFactorsThrough h f, Nonempty sq.sq.Extension

end ValuativeCriterion.Along

end AlgebraicGeometry.AlgebraicSpace
