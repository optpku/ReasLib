/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.LciSurjective
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.LciFormallySmooth
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FiniteHilbertStack
open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 97.15.4: The positive-degree LCI Hilbert coproduct of a flat,
surjective, locally finitely presented morphism representable by algebraic spaces
is surjective on objects. -/

