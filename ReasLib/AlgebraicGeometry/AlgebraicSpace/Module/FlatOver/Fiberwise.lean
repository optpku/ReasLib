/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.Algebra.Module.Flat.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber.Point
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Local
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Composition

/-!
# Fibrewise relative flatness at a point of an algebraic space

In a commutative triangle of algebraic spaces, relative flatness of a quasi-coherent module
along the fibre of `X ⟶ Z` over the fibre of `Y ⟶ Z` at a point of `|X|` may be tested on
étale stalks, on the field-valued fibre product, or on an étale scheme presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint
open CategoryTheory.Limits IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace Modules

variable {X Y Z : AlgebraicSpace S}

end Modules

variable {X Y Z : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
