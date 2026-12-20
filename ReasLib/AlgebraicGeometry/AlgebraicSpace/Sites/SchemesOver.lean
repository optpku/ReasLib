/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Schemes over an algebraic space

Scheme-valued points over an algebraic space are fibers of its functor of points.
The category of schemes over that space carries the induced fppf topology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite ConcreteCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SchemesOver

/-- The Yoneda identification of an `Over B` morphism out of a scheme over `B` with a
scheme-valued point of the underlying algebraic space. -/
def toFunctorOfPoints {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    {T : Over S} {σ : ofOver T ⟶ B} (f : Over.mk σ ⟶ U) :
    U.left.functorOfPoints.obj (op T) :=
  yonedaEquiv (f.left : yoneda.obj T ⟶ U.left.functorOfPoints)

/-- `toFunctorOfPoints` is `yonedaEquiv` of the underlying algebraic-space morphism. -/
theorem toFunctorOfPoints_eq {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    {T : Over S} {σ : ofOver T ⟶ B} (f : Over.mk σ ⟶ U) :
    toFunctorOfPoints f =
      yonedaEquiv (f.left : yoneda.obj T ⟶ U.left.functorOfPoints) :=
  rfl

/-- The fiber of scheme-valued points of `U` over a structure morphism `σ`. -/
def schemePointFiber {S : Scheme.{u}} {B : AlgebraicSpace S} (U : Over B)
    {T : Over S} (σ : ofOver T ⟶ B) : Type u :=
  { x : U.left.functorOfPoints.obj (op T) //
      U.hom.app (op T) x = yonedaEquiv σ }

/-- A point of `schemePointFiber` maps to `σ` in `B`. -/
theorem mem_schemePointFiber {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    {T : Over S} {σ : ofOver T ⟶ B} (x : schemePointFiber U σ) :
    U.hom.app (op T) x.val = yonedaEquiv σ :=
  x.property

/-- The Yoneda identification of an `Over B` morphism lands in the fiber over `σ`. -/
theorem toFunctorOfPoints_hom_eq {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    {T : Over S} {σ : ofOver T ⟶ B} (f : Over.mk σ ⟶ U) :
    U.hom.app (op T) (toFunctorOfPoints f) = yonedaEquiv σ :=
  ((yonedaEquiv_comp
      (f.left : yoneda.obj T ⟶ U.left.functorOfPoints) U.hom).symm).trans
    (congrArg yonedaEquiv f.w)

/-- The fiber representative of an `Over B` morphism. -/
def toFunctorOfPointsFiber {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    {T : Over S} {σ : ofOver T ⟶ B} (f : Over.mk σ ⟶ U) :
    schemePointFiber U σ :=
  ⟨toFunctorOfPoints f, toFunctorOfPoints_hom_eq f⟩

/-- `toFunctorOfPointsFiber` forgets to `toFunctorOfPoints`. -/
theorem toFunctorOfPointsFiber_val {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U : Over B} {T : Over S} {σ : ofOver T ⟶ B} (f : Over.mk σ ⟶ U) :
    (toFunctorOfPointsFiber f).val = toFunctorOfPoints f :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.SchemesOver
