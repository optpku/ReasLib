/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.SourceLocus
import StacksCheckRecall

/-!
# Largest open source substack for a morphism property

If `P`, `Q`, `R` are fppf local on the target and stable under base change,
smooth morphisms have `R`, and algebraic-space morphisms with `Q` have a
largest `P`-open source subspace stable under `R`-base change, then a morphism
of algebraic stacks representable by algebraic spaces with `Q` has a largest
open source substack with `P`, stable under 2-fibre product along morphisms
with `R`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.AlgebraicStack.Substack
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 100.9.18. A largest open source substack for a representable
`Q`-morphism exists and remains largest under representable `R`-base change. -/

