/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Absolute

@[expose] public section

open AlgebraicGeometry CategoryTheory TopCat
open scoped AlgebraicGeometry

universe u

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [Scheme.IsCharP X p]

/- Definition 33.36.1: The absolute Frobenius of a scheme in characteristic `p`
has identity underlying topological map and acts on sections by `g ↦ g ^ p`. -/

