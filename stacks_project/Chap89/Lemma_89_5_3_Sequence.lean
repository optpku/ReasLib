/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.NormalizedSequence

/-!
# Finite sequences of normalized blowups of algebraic spaces

A finite composable sequence of normalized blowups at closed points of decent
algebraic spaces. Each bundled step is an ordinary closed-point blowup followed
by the canonical absolute normalization of its source, as in Definition 89.5.1.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

