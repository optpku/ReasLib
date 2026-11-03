/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction.Field
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OnField

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

section FieldRestriction

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {k : Type u} [Field k] (σ : Spec (.of k) ⟶ S) [IsOnField G σ]
variable (k' : Type u) [Field k'] [Algebra k k']

/- Lemma 79.9.5 (1): the canonical map from the restricted arrows to the source pullback
square is surjective. -/

/- Lemma 79.9.5 (2): the canonical map from the restricted arrows to the source pullback
square is flat. -/

/- Lemma 79.9.5 (3): the canonical map from the restricted arrows to the source pullback
square is universally open. -/

/- Lemma 79.9.5 (4): the canonical map from the restricted arrows to the target pullback
square is surjective. -/

/- Lemma 79.9.5 (5): the canonical map from the restricted arrows to the target pullback
square is flat. -/

/- Lemma 79.9.5 (6): the canonical map from the restricted arrows to the target pullback
square is universally open. -/

/- Lemma 79.9.5 (7): the source map of the restricted groupoid is surjective. -/

/- Lemma 79.9.5 (8): the source map of the restricted groupoid is flat. -/

/- Lemma 79.9.5 (9): the source map of the restricted groupoid is universally open. -/

/- Lemma 79.9.5 (10): the target map of the restricted groupoid is surjective. -/

/- Lemma 79.9.5 (11): the target map of the restricted groupoid is flat. -/

/- Lemma 79.9.5 (12): the target map of the restricted groupoid is universally open. -/

/- Lemma 79.9.5 (13): the projection `R ×_{s, U} U' ⟶ R` is surjective. -/

/- Lemma 79.9.5 (14): the projection `R ×_{s, U} U' ⟶ R` is flat. -/

/- Lemma 79.9.5 (15): the projection `R ×_{s, U} U' ⟶ R` is universally open. -/

/- Lemma 79.9.5 (16): the projection `R ×_{s, U} U' ⟶ U'` is surjective. -/

/- Lemma 79.9.5 (17): the projection `R ×_{s, U} U' ⟶ U'` is flat. -/

/- Lemma 79.9.5 (18): the projection `R ×_{s, U} U' ⟶ U'` is universally open. -/

/- Lemma 79.9.5 (19): the projection `U' ×_{U, t} R ⟶ U'` is surjective. -/

/- Lemma 79.9.5 (20): the projection `U' ×_{U, t} R ⟶ U'` is flat. -/

/- Lemma 79.9.5 (21): the projection `U' ×_{U, t} R ⟶ U'` is universally open. -/

/- Lemma 79.9.5 (22): the projection `U' ×_{U, t} R ⟶ R` is surjective. -/

/- Lemma 79.9.5 (23): the projection `U' ×_{U, t} R ⟶ R` is flat. -/

/- Lemma 79.9.5 (24): the projection `U' ×_{U, t} R ⟶ R` is universally open. -/

/- Lemma 79.9.5 (25): the field-extension morphism `U' ⟶ U` is surjective. -/

/- Lemma 79.9.5 (26): the field-extension morphism `U' ⟶ U` is flat. -/

/- Lemma 79.9.5 (27): the field-extension morphism `U' ⟶ U` is universally open. -/

end FieldRestriction

section FieldBase

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {k : Type u} [Field k] (σ : Spec (.of k) ⟶ S) [IsOnField G σ]

/- Lemma 79.9.5 (28): the source map of a groupoid in algebraic spaces on a field is
surjective. -/

/- Lemma 79.9.5 (29): the source map of a groupoid in algebraic spaces on a field is
flat. -/

/- Lemma 79.9.5 (30): the source map of a groupoid in algebraic spaces on a field is
universally open. -/

/- Lemma 79.9.5 (31): the target map of a groupoid in algebraic spaces on a field is
surjective. -/

/- Lemma 79.9.5 (32): the target map of a groupoid in algebraic spaces on a field is
flat. -/

/- Lemma 79.9.5 (33): the target map of a groupoid in algebraic spaces on a field is
universally open. -/

end FieldBase

section FieldRestrictionArrow

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {k : Type u} [Field k] (σ : Spec (.of k) ⟶ S) [IsOnField G σ]
variable (k' : Type u) [Field k'] [Algebra k k']

/- Lemma 79.9.5 (34): the arrow component of the restriction morphism is surjective. -/

/- Lemma 79.9.5 (35): the arrow component of the restriction morphism is flat. -/

/- Lemma 79.9.5 (36): the arrow component of the restriction morphism is universally open. -/

/- Lemma 79.9.5 (37): the arrow component of the restriction morphism is affine. -/

end FieldRestrictionArrow

end AlgebraicGeometry.GroupoidAlgebraicSpace
