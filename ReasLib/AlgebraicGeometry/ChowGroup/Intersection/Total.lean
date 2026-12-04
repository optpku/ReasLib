/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Over
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Graph
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.Components
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Smooth
public import ReasLib.AlgebraicGeometry.ChowGroup.TotalFundamental
public import ReasLib.AlgebraicGeometry.ChowGroup.Rational
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Imports for intersections on total Chow groups

This module re-exports intersection products built from exterior products and diagonal
Gysin maps, along with graph Gysin maps for morphisms of smooth schemes over a field.
Its imports also supply total Chow groups, the relative dimensions occurring at generic
points, and tensor product machinery for rational coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SchemeOverField AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules 
open scoped BigOperators TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

variable {k : Type u} [Field k]

namespace Total

end Total

namespace DimensionCompleted

end DimensionCompleted

end AlgebraicGeometry.ChowGroup
