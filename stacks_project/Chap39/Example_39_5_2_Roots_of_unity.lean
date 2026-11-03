/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.RootsOfUnity.GroupScheme

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry CategoryTheory.MonObj TensorProduct

universe u

/-
Example 39.5.2 (Roots of unity) (1): For positive `n`, the functor of `n`th roots of
unity over `Spec(ULift ℤ)` is represented by the affine quotient scheme `overInt n`.
-/

/-
Example 39.5.2 (Roots of unity) (2): The representing affine scheme is
`Spec((ULift ℤ)[X] ⧸ (X ^ n - 1))`.
-/

/-
Example 39.5.2 (Roots of unity) (3): The integral roots-of-unity scheme is a
commutative group scheme.
-/

/-
Example 39.5.2 (Roots of unity) (4): Multiplication is dual to the coordinate-ring
map sending `X` to `X ⊗ₜ X`.
-/

/-
Example 39.5.2 (Roots of unity) (5): Base change to any scheme `S` is a
commutative group scheme over `S`.
-/

/-
Example 39.5.2 (Roots of unity) (6): The points of the base-changed group scheme
are the `n`th roots of unity in global sections.
-/

/-
Example 39.5.2 (Roots of unity) (7): The base-changed affine scheme represents the
roots-of-unity functor over `S`.
-/

