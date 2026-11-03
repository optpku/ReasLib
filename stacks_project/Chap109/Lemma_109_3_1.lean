/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Classifying

/-! # Classification of families of curves over algebraic spaces -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 109.3.1: for every morphism of algebraic spaces T ⟶ B, relative morphisms
into B-Curves identify with absolute morphisms into Curves and classify flat, proper,
finitely presented families over T of relative dimension at most one. -/

