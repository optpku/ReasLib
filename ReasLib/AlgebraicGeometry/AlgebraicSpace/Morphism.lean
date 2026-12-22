/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# Morphisms of algebraic spaces

A morphism of algebraic spaces over a scheme `S` is a morphism of their functors of points.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces over a scheme `S` is a morphism of their functors of
points. -/
abbrev Hom {S : Scheme.{u}} (F F' : AlgebraicSpace S) :=
  F.functorOfPoints ⟶ F'.functorOfPoints

noncomputable section

/-- The morphism of algebraic spaces over `S` induced by a morphism of schemes over `S`. -/
def ofOverMap {S : Scheme.{u}} {U V : Over S} (f : U ⟶ V) : ofOver U ⟶ ofOver V :=
  (yoneda.map f : yoneda.obj U ⟶ yoneda.obj V)

/-- `ofOverMap f` is the Yoneda image of a morphism of schemes over `S`. -/
theorem ofOverMap_eq {S : Scheme.{u}} {U V : Over S} (f : U ⟶ V) :
    ofOverMap f = yoneda.map f := rfl

variable {S : Scheme.{u}}

/-- The morphism of algebraic spaces associated to a Yoneda section of `X`. -/
def homOfYonedaSection {X : AlgebraicSpace S} {U : (Over S)ᵒᵖ}
    (α : X.functorOfPoints.obj U) : ofOver U.unop ⟶ X :=
  yonedaEquiv.symm α

/-- `homOfYonedaSection` is the Yoneda transpose of a section of the functor of points. -/
theorem homOfYonedaSection_eq {X : AlgebraicSpace S} {U : (Over S)ᵒᵖ}
    (α : X.functorOfPoints.obj U) :
    homOfYonedaSection α = yonedaEquiv.symm α :=
  rfl

/-- The section obtained by evaluating a morphism from a representable at its identity. -/
def yonedaSection {F : AlgebraicSpace S} {U : Over S} (φ : ofOver U ⟶ F) :
    F.functorOfPoints.obj (op U) :=
  yonedaEquiv (φ : yoneda.obj U ⟶ F.functorOfPoints)

/-- `yonedaSection φ` is the Yoneda evaluation of `φ`. -/
theorem yonedaSection_eq {F : AlgebraicSpace S} {U : Over S}
    (φ : ofOver U ⟶ F) :
    yonedaSection φ = yonedaEquiv (φ : yoneda.obj U ⟶ F.functorOfPoints) :=
  rfl

/-- Recover the morphism from its section over the representing scheme. -/
@[simp] theorem homOfYonedaSection_yonedaSection {X : AlgebraicSpace S} {T : Over S}
    (φ : ofOver T ⟶ X) : homOfYonedaSection (U := Opposite.op T) (yonedaSection φ) = φ :=
  yonedaEquiv.symm_apply_apply φ

/-- Recover a section from the morphism it represents. -/
@[simp] theorem yonedaSection_homOfYonedaSection {X : AlgebraicSpace S} {T : Over S}
    (x : X.functorOfPoints.obj (Opposite.op T)) :
    yonedaSection (homOfYonedaSection (U := Opposite.op T) x) = x :=
  yonedaEquiv.apply_symm_apply x

end

end AlgebraicGeometry.AlgebraicSpace
