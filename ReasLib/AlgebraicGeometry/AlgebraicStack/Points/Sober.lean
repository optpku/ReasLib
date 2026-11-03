/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Kolmogorov
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Kolmogorov
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.QuasiSober
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Noetherian

/-!
# Sobriety of points of decent algebraic stacks

The canonical point space of a decent algebraic stack is sober if the stack is
locally Noetherian or its inertia projection is quasi-compact. In the locally
Noetherian case, the point space is also locally Noetherian.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicStack
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsDecent

end AlgebraicGeometry.AlgebraicStack.IsDecent
