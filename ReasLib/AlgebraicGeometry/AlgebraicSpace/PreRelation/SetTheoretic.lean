/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Lambda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeConditions

/-!
# Set-theoretic (pre-)equivalence relations

A pre-relation on an algebraic space is a set-theoretic pre-equivalence relation when the
relation on algebraically closed field-valued points, allowing a field-extension witness, is
an equivalence relation. It is a set-theoretic equivalence relation when this holds and the
defining map is universally injective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open scoped Cardinal

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The morphism of algebraic spaces over `S` induced by a field extension `K/k`. -/
def fieldExtensionOverMap {S : Scheme.{u}} {k : Type u} (K : Type u)
    [Field k] [Field K] [Algebra k K] (σ : Spec (.of k) ⟶ S) :
    ofOver (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ σ)) ⟶
      ofOver (Over.mk σ) :=
  ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap k K))) rfl

/-- Restriction of a `B`-point along a field extension `K/k`. -/
def restrictAlongFieldExtension {S : Scheme.{u}} {B : AlgebraicSpace S} {Y : Over B}
    {k : Type u} (K : Type u) [Field k] [Field K] [Algebra k K] {σ : Spec (.of k) ⟶ S}
    {τ : ofOver (Over.mk σ) ⟶ B} (f : Over.mk τ ⟶ Y) :
    Over.mk (fieldExtensionOverMap K σ ≫ τ) ⟶ Y :=
  (Over.homMk (fieldExtensionOverMap K σ) :
      Over.mk (fieldExtensionOverMap K σ ≫ τ) ⟶ Over.mk τ) ≫ f

namespace PreRelation

/-- The set-theoretic relation `~_R` on `U(k)`: `x` and `y` are related when some field
extension `K/k` carries an `R(K)`-point with source `x` and target `y`. -/
def setTheoreticPointRel {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {k : Type u} [Field k] [IsAlgClosed k] {σ : Spec (.of k) ⟶ S}
    (τ : ofOver (Over.mk σ) ⟶ B) (x y : Over.mk τ ⟶ U) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K)
    (r : Over.mk (fieldExtensionOverMap K σ ≫ τ) ⟶ P.left),
    r ≫ P.s = restrictAlongFieldExtension K x ∧
      r ≫ P.t = restrictAlongFieldExtension K y

/-- A pre-relation is a set-theoretic pre-equivalence relation when `~_R` is an
equivalence relation on `U(k)` for every algebraically closed field `k` over `B`. -/
def IsSetTheoreticPreEquivalence {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {σ : Spec (.of k) ⟶ S}
    (τ : ofOver (Over.mk σ) ⟶ B), Equivalence (P.setTheoreticPointRel τ)

end PreRelation

end AlgebraicGeometry.AlgebraicSpace
