/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Invariant

/-!
# Categorical quotients of pre-relations

A categorical quotient of a pre-relation is a universal morphism equalizing its two
projections, either in the ambient over-category or in a full subcategory.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

/-- The cofork of the two projections of a pre-relation, with coequalizer candidate `φ`. -/
def cofork {S : Scheme.{u}} {B : AlgebraicSpace S} {U X : Over B}
    (P : PreRelation U) {φ : U ⟶ X} (h : P.IsInvariantHom φ) : Cofork P.t P.s :=
  Cofork.ofπ φ h

/-- A morphism `φ : U ⟶ X` is a categorical quotient of `P` when it is invariant and
every invariant morphism out of `U` factors uniquely through `φ`. -/
@[mk_iff]
class IsCategoricalQuotient {S : Scheme.{u}} {B : AlgebraicSpace S} {U X : Over B}
    (P : PreRelation U) (φ : U ⟶ X) : Prop where
  /-- The morphism equalizes the two projections of the pre-relation. -/
  invariant : P.IsInvariantHom φ
  /-- Every invariant morphism out of `U` factors uniquely through `φ`. -/
  unique_desc {Y : Over B} (ψ : U ⟶ Y) (hψ : P.IsInvariantHom ψ) :
    ∃! χ : X ⟶ Y, φ ≫ χ = ψ

/-- A morphism `φ : U ⟶ X` is a categorical quotient of `P` in a full subcategory `C`
when the relevant objects lie in `C`, `φ` is invariant, and invariant morphisms in `C`
factor uniquely through `φ`. -/
@[mk_iff]
class IsCategoricalQuotientIn {S : Scheme.{u}} {B : AlgebraicSpace S} {U X : Over B}
    (P : PreRelation U) (C : ObjectProperty (Over B)) (φ : U ⟶ X) : Prop where
  /-- The space `U` lies in `C`. -/
  obj_U : C U
  /-- The source of the pre-relation lies in `C`. -/
  obj_R : C P.left
  /-- The target of `φ` lies in `C`. -/
  obj_X : C X
  /-- The morphism equalizes the two projections of the pre-relation. -/
  invariant : P.IsInvariantHom φ
  /-- Every invariant morphism in `C` out of `U` factors uniquely through `φ`. -/
  unique_desc {Y : Over B} (hY : C Y) (ψ : U ⟶ Y) (hψ : P.IsInvariantHom ψ) :
    ∃! χ : X ⟶ Y, φ ≫ χ = ψ

/-- An object of `Over B` as an object of the full subcategory cut out by `C`. -/
def asObj {S : Scheme.{u}} {B : AlgebraicSpace S} {C : ObjectProperty (Over B)}
    {X : Over B} (hX : C X) : C.FullSubcategory :=
  ⟨X, hX⟩

end PreRelation
end AlgebraicGeometry.AlgebraicSpace

