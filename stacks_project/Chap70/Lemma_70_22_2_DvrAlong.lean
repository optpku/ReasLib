/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.DVR.Factorization

/-!
# DVR valuative uniqueness along a morphism of algebraic spaces

A morphism of algebraic spaces satisfies the uniqueness part of the DVR
valuative criterion along a second morphism when every valuative square whose
generic arrow factors through that morphism, and whose ring is a discrete
valuation ring, has at most one dotted lift.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ValuativeCriterion.DVR.Along

#check (AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.DVR.Along.Uniqueness :
  ∀ {S : Scheme.{u}} {U X Y : AlgebraicSpace S} (h : U ⟶ X) (f : X ⟶ Y), Prop)

end ValuativeCriterion.DVR.Along

end AlgebraicGeometry.AlgebraicSpace
