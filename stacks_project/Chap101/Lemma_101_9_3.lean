/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Morphism.Affine
import StacksCheckRecall

/-!
# Composition of affine morphisms of algebraic stacks

The composition of a pair of affine morphisms of algebraic stacks is affine.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Lemma 101.9.3: compositions of affine morphisms of algebraic stacks are
affine. -/

