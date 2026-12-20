/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Groupoid extensions of equivalence relations on algebraic spaces

An internal equivalence relation over an algebraic space determines composition, identities,
and inverses, and extends uniquely to a groupoid with the same objects and endpoint maps.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/-- The canonical composition morphism on composable arrows of an internal equivalence relation
over an algebraic space. -/
def composition {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B} (P : PreRelation U)
    [IsEquivalenceRelation P.t P.s] : pullback P.s P.t ⟶ P.left :=
  let hP : EquivalenceRelation P.t P.s :=
    Classical.choice
      (IsEquivalenceRelation.nonempty_equivalenceRelation :
        Nonempty (EquivalenceRelation P.t P.s))
  let T := hP.toTransitiveRelation
  PullbackCone.IsLimit.lift T.isLimit (pullback.fst P.s P.t) (pullback.snd P.s P.t)
      pullback.condition ≫ T.t

/-- The identity-arrow map of an internal equivalence relation is its reflexivity morphism. -/
def identity {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B} (P : PreRelation U)
    [IsEquivalenceRelation P.t P.s] : U ⟶ P.left :=
  let hP : EquivalenceRelation P.t P.s :=
    Classical.choice
      (IsEquivalenceRelation.nonempty_equivalenceRelation :
        Nonempty (EquivalenceRelation P.t P.s))
  hP.toReflexiveRelation.r

/-- The inverse-arrow map of an internal equivalence relation is its symmetry morphism. -/
def inverse {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B} (P : PreRelation U)
    [IsEquivalenceRelation P.t P.s] : P.left ⟶ P.left :=
  let hP : EquivalenceRelation P.t P.s :=
    Classical.choice
      (IsEquivalenceRelation.nonempty_equivalenceRelation :
        Nonempty (EquivalenceRelation P.t P.s))
  hP.toSymmetricRelation.s

/-- A groupoid extends a pre-relation when its objects, arrows, source, and target are fixed
by that pre-relation. -/
def IsGroupoidExtension {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) (G : GroupoidAlgebraicSpace B) : Prop :=
  G.U = U ∧ G.R = P.left ∧ HEq G.s P.s ∧ HEq G.t P.t

end AlgebraicGeometry.AlgebraicSpace.PreRelation
