/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Dense
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.DVR
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# Complete DVR valuative criteria for morphisms of algebraic spaces
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces satisfies the uniqueness part of the complete
DVR valuative criterion if every valuative commutative square whose ring is a
complete discrete valuation ring has at most one lift. -/
class ValuativeCriterion.CompleteDVR.Uniqueness {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every complete DVR valuative square has at most one dotted lift. -/
  subsingleton_liftStruct :
    ∀ sq : ValuativeCommSq f,
      IsDiscreteValuationRing sq.R → IsCompleteLocalRing sq.R →
        Subsingleton sq.commSq.LiftStruct

namespace ValuativeCriterion.CompleteDVR.Uniqueness

end ValuativeCriterion.CompleteDVR.Uniqueness

/-- A morphism of algebraic spaces satisfies the existence part of the complete
DVR valuative criterion if every valuative commutative square whose ring is a
complete discrete valuation ring admits an extension `A ⊂ A'` of complete
discrete valuation rings together with a unique lift `Spec(A') ⟶ X`. -/
class ValuativeCriterion.CompleteDVR.Existence {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every complete DVR valuative square admits a complete DVR extension with a
  unique lift `Spec(A') ⟶ X` of the extended square. -/
  nonempty_extension :
    ∀ sq : ValuativeCommSq f,
      IsDiscreteValuationRing sq.R → IsCompleteLocalRing sq.R →
        ∃ e : sq.Extension,
          IsDiscreteValuationRing e.R' ∧ IsCompleteLocalRing e.R' ∧
            Subsingleton e.outerCommSq.LiftStruct

namespace ValuativeCriterion.CompleteDVR.Existence

end ValuativeCriterion.CompleteDVR.Existence

/-- A morphism of algebraic spaces satisfies the complete DVR valuative criterion
if it satisfies both the uniqueness and existence parts. -/
class ValuativeCriterion.CompleteDVR {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop
    extends ValuativeCriterion.CompleteDVR.Uniqueness f,
      ValuativeCriterion.CompleteDVR.Existence f

namespace ValuativeCriterion.CompleteDVR

end ValuativeCriterion.CompleteDVR

namespace ValuativeCriterion.DVR.Uniqueness

end ValuativeCriterion.DVR.Uniqueness

namespace ValuativeCriterion.DVR.Existence

end ValuativeCriterion.DVR.Existence

end AlgebraicGeometry.AlgebraicSpace
