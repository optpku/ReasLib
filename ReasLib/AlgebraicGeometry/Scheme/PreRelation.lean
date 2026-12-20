/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Subobject.MonoOver

/-!
# Relations on a scheme over a base

This module records pre-relations and relations in the slice category of schemes over a base.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- A pre-relation on `U` over `S` is an object over `U ⨯ U` in `Over S`. -/
abbrev PreRelation {S : Scheme.{u}} (U : Over S) := Over (U ⨯ U)

namespace PreRelation

/-- Construct a pre-relation from its source object and its map to `U ⨯ U`. -/
def ofHom {S : Scheme.{u}} {U R : Over S} (j : R ⟶ U ⨯ U) : PreRelation U :=
  Over.mk j

/-- The first projection of a pre-relation. -/
def t {S : Scheme.{u}} {U : Over S} (P : PreRelation U) : P.left ⟶ U :=
  P.hom ≫ prod.fst

/-- The second projection of a pre-relation. -/
def s {S : Scheme.{u}} {U : Over S} (P : PreRelation U) : P.left ⟶ U :=
  P.hom ≫ prod.snd

/-- The map on `T/S`-valued points induced by the two projections of a pre-relation. -/
def pointMap {S : Scheme.{u}} {U : Over S} (P : PreRelation U) (T : Over S) :
    (T ⟶ P.left) → (T ⟶ U) × (T ⟶ U) :=
  fun r ↦ (r ≫ P.t, r ≫ P.s)

/-- The image relation on the `T/S`-valued points of `U`. -/
def pointRel {S : Scheme.{u}} {U : Over S} (P : PreRelation U) (T : Over S) :
    (T ⟶ U) → (T ⟶ U) → Prop :=
  fun x y ↦ ∃ r : T ⟶ P.left, r ≫ P.t = x ∧ r ≫ P.s = y

/-- A pre-relation is a pre-equivalence relation when every induced point relation is an
equivalence relation. -/
def IsPreEquivalence {S : Scheme.{u}} {U : Over S} (P : PreRelation U) : Prop :=
  ∀ T : Over S, Equivalence (P.pointRel T)

end PreRelation

/-- A relation on `U` over `S` is a monomorphism into `U ⨯ U` in `Over S`. -/
abbrev Relation {S : Scheme.{u}} (U : Over S) := MonoOver (U ⨯ U)

namespace Relation

/-- Forget the monomorphism property of a relation. -/
def toPreRelation {S : Scheme.{u}} {U : Over S} (Q : Relation U) : PreRelation U :=
  Q.obj

/-- Regard a pre-relation with monic defining arrow as a relation. -/
def ofPreRelation {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    [Mono P.hom] : Relation U :=
  MonoOver.mk P.hom

end Relation

namespace PreRelation

end PreRelation

end AlgebraicGeometry.Scheme
