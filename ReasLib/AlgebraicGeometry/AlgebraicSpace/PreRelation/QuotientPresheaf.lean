/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Quot

/-!
# Quotient presheaf of a pre-relation on an algebraic space

This module constructs the objectwise quotient of scheme-valued points of `U` by the
image of a pre-relation `j : R ⟶ U ⨯ U` over a base algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite ConcreteCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

variable {S : Scheme.{u}} [CategoryTheory.Limits.HasPullbacks (AlgebraicSpace S)]

/-- The generating relation on scheme-valued points of `U`: the image of `j` on
`T`-points over `S`. -/
def schemePointRel {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) (T : Over S) :
    U.left.functorOfPoints.obj (op T) → U.left.functorOfPoints.obj (op T) → Prop :=
  fun x y ↦ ∃ r : P.left.left.functorOfPoints.obj (op T),
    P.t.left.app (op T) r = x ∧ P.s.left.app (op T) r = y

/-- Restriction of schemes over `S` preserves the generating image of `j`. -/
theorem schemePointRel_precomp {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {T T' : Over S} (f : T' ⟶ T)
    {x y : U.left.functorOfPoints.obj (op T)} (h : P.schemePointRel T x y) :
    P.schemePointRel T' (U.left.functorOfPoints.map f.op x)
      (U.left.functorOfPoints.map f.op y) :=
  match h with
  | ⟨r, hx, hy⟩ =>
    ⟨P.left.left.functorOfPoints.map f.op r,
      (NatTrans.naturality_apply P.t.left f.op r).trans
        (ConcreteCategory.congr_arg (U.left.functorOfPoints.map f.op) hx),
      (NatTrans.naturality_apply P.s.left f.op r).trans
        (ConcreteCategory.congr_arg (U.left.functorOfPoints.map f.op) hy)⟩

/-- Restriction of quotient classes is induced by restriction of scheme-valued points. -/
def quotientRestrict {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {T T' : Over S} (f : T' ⟶ T) :
    Quot (P.schemePointRel T) → Quot (P.schemePointRel T') :=
  Quot.map (U.left.functorOfPoints.map f.op) fun _ _ h ↦ P.schemePointRel_precomp f h

/-- Related scheme-valued points of `U` have the same image in `B`. -/
theorem schemePointRel_hom_eq {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {T : Over S}
    {x y : U.left.functorOfPoints.obj (op T)} (h : P.schemePointRel T x y) :
    U.hom.app (op T) x = U.hom.app (op T) y :=
  match h with
  | ⟨r, hx, hy⟩ =>
    (ConcreteCategory.congr_arg (U.hom.app (op T)) hx.symm).trans <|
      (CategoryTheory.comp_apply (P.t.left.app (op T)) (U.hom.app (op T)) r).symm.trans <|
        (ConcreteCategory.congr_hom (NatTrans.congr_app P.t.w (op T)) r).trans <|
          (ConcreteCategory.congr_hom (NatTrans.congr_app P.s.w.symm (op T)) r).trans <|
            (CategoryTheory.comp_apply (P.s.left.app (op T)) (U.hom.app (op T)) r).trans <|
              ConcreteCategory.congr_arg (U.hom.app (op T)) hy

end AlgebraicGeometry.AlgebraicSpace.PreRelation
