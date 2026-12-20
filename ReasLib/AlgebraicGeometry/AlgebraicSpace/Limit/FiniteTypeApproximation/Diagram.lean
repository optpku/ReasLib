/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Factorization diagrams for finite-type approximation

For morphisms `f : X ⟶ B` and `π : B ⟶ Bi` of algebraic spaces, a diagram
factors `f ≫ π` through an intermediate space `W`. The under category of
`f ≫ π` in the slice over `Bi` packages these factorizations as objects and
the maps between intermediate spaces that preserve both legs as morphisms.
The construction applies to arbitrary factorizations of the composite.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A bundled factorization of `f ≫ π` through an intermediate algebraic space. -/
abbrev FiniteTypeApproximationDiagram {S : Scheme.{u}} {X B Bi : AlgebraicSpace S}
    (f : X ⟶ B) (π : B ⟶ Bi) :=
  Under (Over.mk (f ≫ π) : Over Bi)

namespace FiniteTypeApproximationDiagram

variable {S : Scheme.{u}} {X B Bi : AlgebraicSpace S} {f : X ⟶ B} {π : B ⟶ Bi}

/-- Construct a bundled factorization from a commuting square of algebraic spaces. -/
abbrev mk (W : AlgebraicSpace S) (toW : X ⟶ W) (toBi : W ⟶ Bi)
    (comm : CommSq toW f toBi π) :
    FiniteTypeApproximationDiagram f π :=
  Under.mk
    (Over.homMk toW comm.w :
      (Over.mk (f ≫ π) : Over Bi) ⟶ Over.mk toBi)

/-- The intermediate algebraic space in a finite-type approximation diagram. -/
abbrev W (D : FiniteTypeApproximationDiagram f π) : AlgebraicSpace S :=
  D.right.left

/-- The morphism from the source to the intermediate algebraic space. -/
abbrev toW (D : FiniteTypeApproximationDiagram f π) : X ⟶ D.W :=
  D.hom.left

/-- The morphism from the intermediate algebraic space to the stage algebraic space. -/
abbrev toBi (D : FiniteTypeApproximationDiagram f π) : D.W ⟶ Bi :=
  D.right.hom

/-- The morphisms in a finite-type approximation diagram form a commuting square. -/
abbrev comm (D : FiniteTypeApproximationDiagram f π) :
    CommSq D.toW f D.toBi π :=
  CommSq.mk D.hom.w

end FiniteTypeApproximationDiagram

end AlgebraicGeometry.AlgebraicSpace
