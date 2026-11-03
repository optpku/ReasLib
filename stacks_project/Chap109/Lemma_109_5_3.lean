/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.StructureMorphism
import StacksCheckRecall

/-!
# Lemma 109.5.3

The structure morphism of `Curves` is quasi-separated and locally of finite
presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces
open scoped Bicategory

noncomputable section

universe u

/- Lemma 109.5.3 (1): the canonical morphism from the stack of curves to
Spec(ℤ) is quasi-separated. -/

/- Lemma 109.5.3 (2): the canonical morphism from the stack of curves to
Spec(ℤ) is locally of finite presentation. -/

