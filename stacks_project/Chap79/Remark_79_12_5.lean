/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Algebra
import StacksCheckRecall

/-! # Finite-part sheaves as algebras over the base -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.FinitePart

universe u

/- Remark 79.12.5
The finite-part sheaf of a separated morphism is a non-unital algebra over the
field with two elements, with symmetric difference as addition and intersection
as multiplication, compatibly with restriction. -/

