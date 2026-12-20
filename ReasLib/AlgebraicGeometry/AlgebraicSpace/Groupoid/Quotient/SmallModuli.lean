/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.SmallInvariant
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Saturation
import ReasLib.CategoryTheory.Zigzag.Groupoid

/-!
# Categorical moduli spaces versus categorical quotients

For a flat, locally finitely presented groupoid in algebraic spaces, a morphism
out of the quotient stack is a (uniform) categorical moduli space if and only if
the associated atlas composite is a (uniform) categorical quotient. The same
comparison holds in a full subcategory of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The base-changed source map `R' ⟶ U'` of a morphism `φ : U ⟶ Y`, induced
by `G.s.left` on `R' = Y' ×_Y R` and `U' = Y' ×_Y U`. -/
def baseChangeSrc {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {Y Y' : AlgebraicSpace S}
    (φ : G.U.left ⟶ Y) (h : Y' ⟶ Y) :
    CategoryTheory.Limits.pullback (G.s.left ≫ φ) h ⟶ CategoryTheory.Limits.pullback φ h :=
  CategoryTheory.Limits.pullback.lift (CategoryTheory.Limits.pullback.fst (G.s.left ≫ φ) h ≫ G.s.left)
    (CategoryTheory.Limits.pullback.snd (G.s.left ≫ φ) h)
    ((Category.assoc (CategoryTheory.Limits.pullback.fst (G.s.left ≫ φ) h) G.s.left φ).trans
      CategoryTheory.Limits.pullback.condition)

/-- The base-changed target map `R' ⟶ U'` of an invariant morphism `φ`, induced
by `G.t.left` on the same chosen `R' = Y' ×_Y R` as `baseChangeSrc`. -/
def baseChangeTgt {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {Y Y' : AlgebraicSpace S}
    (φ : G.U.left ⟶ Y) (hφ : G.IsInvariantHom φ) (h : Y' ⟶ Y) :
    CategoryTheory.Limits.pullback (G.s.left ≫ φ) h ⟶ CategoryTheory.Limits.pullback φ h :=
  CategoryTheory.Limits.pullback.lift (CategoryTheory.Limits.pullback.fst (G.s.left ≫ φ) h ≫ G.t.left)
    (CategoryTheory.Limits.pullback.snd (G.s.left ≫ φ) h)
    ((Category.assoc (CategoryTheory.Limits.pullback.fst (G.s.left ≫ φ) h) G.t.left φ).trans
      ((congrArg (fun g ↦ CategoryTheory.Limits.pullback.fst (G.s.left ≫ φ) h ≫ g) hφ).trans
        CategoryTheory.Limits.pullback.condition))

end AlgebraicGeometry.GroupoidAlgebraicSpace
