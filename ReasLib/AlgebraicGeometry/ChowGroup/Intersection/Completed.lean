/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Clopen
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Smooth
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Total
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Operations

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.SchemeOverField AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.DimensionCompleted

variable {k : Type u} [Field k]

variable {X Y : SchemeOverField k} [Smooth X.hom] [Smooth Y.hom]

end AlgebraicGeometry.ChowGroup.DimensionCompleted
