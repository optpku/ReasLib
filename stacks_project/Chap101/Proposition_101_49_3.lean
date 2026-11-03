/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Sober
import StacksCheckRecall

/-!
# Sober points of decent algebraic stacks with quasi-compact inertia

The points space of a decent algebraic stack whose inertia morphism is
quasi-compact is sober in the sense of Topology, Definition 5.8.6.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicStack

open scoped Bicategory

universe u

/- Proposition 101.49.3: The point space of a decent algebraic stack with
quasi-compact inertia projection is sober. -/

