/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.MorphismProperty.LocalAtSource
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

/- Lemma 100.3.5 (1): if `P` is étale-local on the source and `f` is a
surjective étale 1-morphism of algebraic stacks representable by algebraic
spaces, then `has P (f ≫ g)` implies `has P g`. -/

/- Lemma 100.3.5 (2): if `P` is smooth-local on the source and `f` is a
surjective smooth 1-morphism of algebraic stacks representable by algebraic
spaces, then `has P (f ≫ g)` implies `has P g`. -/

/- Lemma 100.3.5 (3): if `P` is syntomic-local on the source and `f` is a
surjective syntomic 1-morphism of algebraic stacks representable by algebraic
spaces, then `has P (f ≫ g)` implies `has P g`. -/

/- Lemma 100.3.5 (4): if `P` is fppf-local on the source and `f` is a
surjective flat locally of finite presentation 1-morphism of algebraic stacks
representable by algebraic spaces, then `has P (f ≫ g)` implies `has P g`. -/

