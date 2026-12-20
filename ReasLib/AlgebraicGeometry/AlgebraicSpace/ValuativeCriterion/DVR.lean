/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion

/-!
# DVR valuative criterion for morphisms of algebraic spaces

A morphism of algebraic spaces satisfies the uniqueness part of the DVR
valuative criterion when every valuative square whose ring is a discrete
valuation ring has at most one lift, the existence part when every such square
has a lift, and the DVR valuative criterion when every such square has a unique lift.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces satisfies the uniqueness part of the DVR
valuative criterion if every valuative commutative square whose ring is a
discrete valuation ring has at most one lift. -/
@[mk_iff]
class ValuativeCriterion.DVR.Uniqueness {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every DVR valuative square has at most one dotted lift. -/
  subsingleton_liftStruct :
    ∀ sq : ValuativeCommSq f, IsDiscreteValuationRing sq.R → Subsingleton sq.commSq.LiftStruct

namespace ValuativeCriterion.DVR.Uniqueness

end ValuativeCriterion.DVR.Uniqueness

/-- A morphism of algebraic spaces satisfies the existence part of the DVR
valuative criterion if every valuative commutative square whose ring is a
discrete valuation ring has a lift. -/
@[mk_iff]
class ValuativeCriterion.DVR.Existence {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every DVR valuative square has a dotted lift. -/
  nonempty_liftStruct :
    ∀ sq : ValuativeCommSq f, IsDiscreteValuationRing sq.R → Nonempty sq.commSq.LiftStruct

namespace ValuativeCriterion.DVR.Existence

end ValuativeCriterion.DVR.Existence

/-- A morphism of algebraic spaces satisfies the DVR valuative criterion if
every valuative commutative square whose ring is a discrete valuation ring has
a unique lift. -/
@[mk_iff]
class ValuativeCriterion.DVR {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop
    extends ValuativeCriterion.DVR.Uniqueness f, ValuativeCriterion.DVR.Existence f

namespace ValuativeCriterion.DVR

end ValuativeCriterion.DVR

end AlgebraicGeometry.AlgebraicSpace
