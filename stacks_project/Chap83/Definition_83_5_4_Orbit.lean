/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.GeometricOrbit
public import Mathlib.Logic.Relation
public import stacks_project.Chap78.Definition_78_4_1_PreRelation
public import stacks_project.Chap66.Definition_66_19_1_GeometricPoint

/-!
# Geometric orbits of a pre-relation

This module records weak and ordinary equivalence of slice points of a pre-relation, together
with the corresponding orbit sets. Images of geometric `k`-points in an overfield are formed by
precomposition with the slice morphism of a field-valued factorization.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

#check (AlgebraicGeometry.AlgebraicSpace.FieldValuedPoint.Factorization.sliceHom :
  ∀ {S : Scheme.{u}} {X : AlgebraicSpace S}
    {p q : AlgebraicGeometry.AlgebraicSpace.FieldValuedPoint X},
    AlgebraicGeometry.AlgebraicSpace.FieldValuedPoint.Factorization p q →
      (Over.mk p.hom ⟶ Over.mk q.hom))

#check (AlgebraicGeometry.AlgebraicSpace.PreRelation.weaklyEquivalent :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B},
    AlgebraicGeometry.AlgebraicSpace.PreRelation U →
      (T : Over B) → (x y : T ⟶ U) → Prop)

#check (AlgebraicGeometry.AlgebraicSpace.PreRelation.orbitEquivalent :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B},
    AlgebraicGeometry.AlgebraicSpace.PreRelation U →
      (b : AlgebraicGeometry.AlgebraicSpace.GeometricPoint B) →
      (x y : Over.mk b.hom ⟶ U) → Prop)

#check (AlgebraicGeometry.AlgebraicSpace.PreRelation.weakOrbit :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B},
    AlgebraicGeometry.AlgebraicSpace.PreRelation U →
      (T : Over B) → (x : T ⟶ U) → Set (T ⟶ U))

#check (AlgebraicGeometry.AlgebraicSpace.PreRelation.orbit :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B},
    AlgebraicGeometry.AlgebraicSpace.PreRelation U →
      (b : AlgebraicGeometry.AlgebraicSpace.GeometricPoint B) →
      (x : Over.mk b.hom ⟶ U) → Set (Over.mk b.hom ⟶ U))

