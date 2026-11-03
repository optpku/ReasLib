/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe.Existence
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Decent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Hom.Factorization

/-!
# Factorization through residual gerbes

A morphism of algebraic stacks from a reduced source whose image on points is contained in the
singleton `{x}` factors through a residual gerbe at `x` when the target is
decent or locally Noetherian and its inertia morphism is quasi-compact.
For a locally Noetherian target and a closed point `x`, the factorization holds
without quasi-compactness of inertia.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsResidualGerbe

end AlgebraicGeometry.AlgebraicStack.IsResidualGerbe
