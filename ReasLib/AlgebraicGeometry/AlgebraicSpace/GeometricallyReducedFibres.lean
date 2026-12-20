/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber

/-!
# Morphisms with reduced geometric fibres

A morphism of algebraic spaces has reduced geometric fibres when the fibre over
every geometric point of its target is reduced.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

/-- A morphism of algebraic spaces has reduced geometric fibres if the fibre over
every geometric point of the target is reduced. -/
@[mk_iff]
class HasReducedGeometricFibres {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- The geometric fibre over every geometric point of the target is reduced. -/
  isReduced_geometricFiber (ybar : GeometricPoint Y) :
    IsReduced (fieldFiber f ybar.toFieldValuedPoint)

namespace HasReducedGeometricFibres

end HasReducedGeometricFibres

end AlgebraicGeometry.AlgebraicSpace.Hom
