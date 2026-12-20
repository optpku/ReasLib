/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.DVR

/-!
# DVR valuative existence and uniqueness along a morphism of algebraic spaces

The existence and uniqueness parts of the DVR valuative criterion along a
morphism concern dotted lifts of valuative squares whose generic arrow factors
through that morphism and whose ring is a discrete valuation ring.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ValuativeCriterion.DVR.Along

/-- Every valuative square whose generic arrow factors through `h` and whose ring
is a discrete valuation ring has at most one dotted lift `Spec(A) ⟶ X`. -/
def Uniqueness {S : Scheme.{u}} {U X Y : AlgebraicSpace S} (h : U ⟶ X)
    (f : X ⟶ Y) : Prop :=
  ∀ sq : ValuativeCommSqFactorsThrough h f,
    IsDiscreteValuationRing sq.sq.R → Subsingleton sq.commSq.LiftStruct

/-- Every valuative square whose generic arrow factors through `h` and whose ring
is a discrete valuation ring admits a dotted lift `Spec(A) ⟶ X`. -/
def Existence {S : Scheme.{u}} {U X Y : AlgebraicSpace S} (h : U ⟶ X)
    (f : X ⟶ Y) : Prop :=
  ∀ sq : ValuativeCommSqFactorsThrough h f,
    IsDiscreteValuationRing sq.sq.R → sq.commSq.HasLift

/-- Every valuative square whose generic arrow factors through `h` and whose ring
is a discrete valuation ring admits a unique dotted lift `Spec(A) ⟶ X`. -/
def ExistsUnique {S : Scheme.{u}} {U X Y : AlgebraicSpace S} (h : U ⟶ X)
    (f : X ⟶ Y) : Prop :=
  ∀ sq : ValuativeCommSqFactorsThrough h f,
    IsDiscreteValuationRing sq.sq.R →
      sq.commSq.HasLift ∧ Subsingleton sq.commSq.LiftStruct

namespace ExistsUnique

end ExistsUnique

end ValuativeCriterion.DVR.Along

end AlgebraicGeometry.AlgebraicSpace
