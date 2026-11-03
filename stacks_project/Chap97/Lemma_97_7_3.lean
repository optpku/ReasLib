/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.SurjectiveOnObjects.Representable
import StacksCheckRecall

/-!
# Surjective on objects versus surjective morphisms of groupoid fibrations

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` that is
representable by algebraic spaces is surjective on objects if and only if it is
surjective.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

universe u

/- Lemma 97.7.3: A 1-morphism of categories fibred in groupoids over
`(Sch/S)_fppf` that is representable by algebraic spaces is surjective on
objects if and only if it is surjective. -/

