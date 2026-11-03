/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Slicing
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open scoped Bicategory
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint
open AlgebraicGeometry.AlgebraicStack

universe u

/- Lemma 101.21.1: A regular sequence on a cartesian field fibre of a flat,
locally finitely presented morphism to an algebraic stack cuts out a flat,
locally finitely presented morphism after shrinking around the projected point. -/

