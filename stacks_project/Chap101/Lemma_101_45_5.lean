/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.AutomorphismGroup.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia.BaseChange
import StacksCheckRecall

/-!
# Base change of stabilizer-preserving morphisms

On a cartesian square of algebraic stacks, inducing an isomorphism of
automorphism groups is stable under base change, both at a point and for
the global inertia comparison.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

open AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.AlgebraicStack.automorphismGroup
open AlgebraicGeometry.AlgebraicStack.Inertia

/- Lemma 101.45.5 (1): pointwise stabilizer preservation is stable under
cartesian base change. -/

/- Lemma 101.45.5 (2): equivalence of the canonical inertia comparison is
stable under cartesian base change. -/

