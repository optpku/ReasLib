/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Graph
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Intersection
public import ReasLib.AlgebraicGeometry.CycleGroup.Degree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Curve.Nonconstant
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Regularity
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Product
import ReasLib.AlgebraicGeometry.Correspondence.Transpose.Graph
import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.Jacobson

/-!
# Imports for endomorphisms of curves

This module brings together graphs of morphisms, diagonals, cycle intersections,
and degrees of cycles on products of varieties. It also re-exports the theory of
nonconstant curve morphisms and the degree given by a finite extension of function
fields.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {k : Type u} [Field k]

variable [IsAlgClosed k]
variable {C : SchemeOverField k} [Curve C] [Smooth C.hom] 

end AlgebraicGeometry.AlgebraicCycle

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k]

end AlgebraicGeometry.Curve
