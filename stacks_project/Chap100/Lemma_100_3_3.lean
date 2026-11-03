/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.MorphismProperty
import StacksCheckRecall

/-!
# Testing representable morphisms of algebraic stacks on one fppf covering

A property of morphisms of algebraic spaces that is fppf local on the target
and stable under base change may be tested on the algebraic-space projection
of one surjective, flat, locally of finite presentation base change of a
morphism of algebraic stacks representable by algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

universe u

/- Lemma 100.3.3: A morphism of algebraic stacks representable by algebraic
spaces has a base-change stable, fppf target-local property if and only if its
projection after a surjective, flat, locally of finite presentation
algebraic-space base change has that property. -/

