/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree.Components
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberRank
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Degrees and Euler characteristics of tensor products on proper curves

This file relates the Euler characteristic of a coherent module tensored with a finite locally
free module to the degree of the latter and the generic fiber rank of the former. It also records
the degree of a tensor product of two finite locally free modules on a proper scheme of dimension
at most one.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
