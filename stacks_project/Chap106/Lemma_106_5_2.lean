/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening.Deformation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Syntomic
import StacksCheckRecall

/-!
# Deformation of morphism properties of algebraic stacks
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open CategoryTheory.FiberedCategoryOver.Groupoids
open CategoryTheory.Bicategory
open scoped Bicategory

universe u

/- Lemma 106.5.2 (1): in a 2-commutative triangle of thickenings of algebraic
stacks, with Y' ⟶ B' locally of finite type, X' ⟶ B' flat and locally of finite
presentation, and both vertical squares 2-fibre products, f is flat if and only
if f' is flat. -/

/- Lemma 106.5.2 (2): under the same hypotheses, f is an isomorphism if and only
if f' is an isomorphism. -/

/- Lemma 106.5.2 (3): under the same hypotheses, f is an open immersion if and
only if f' is an open immersion. -/

/- Lemma 106.5.2 (4): under the same hypotheses, f is a monomorphism if and only
if f' is a monomorphism. -/

/- Lemma 106.5.2 (5): under the same hypotheses, f is locally quasi-finite if and
only if f' is locally quasi-finite. -/

/- Lemma 106.5.2 (6): under the same hypotheses, f is syntomic if and only if f'
is syntomic. -/

/- Lemma 106.5.2 (7): under the same hypotheses, f is smooth if and only if f' is
smooth. -/

/- Lemma 106.5.2 (8): under the same hypotheses, f is unramified if and only if
f' is unramified. -/

/- Lemma 106.5.2 (9): under the same hypotheses, f is étale if and only if f' is
étale. -/

/- Lemma 106.5.2 (10): under the same hypotheses, f is finite if and only if f'
is finite. -/

