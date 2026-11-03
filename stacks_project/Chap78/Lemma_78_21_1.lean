/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Functoriality
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 78.21.1: Let `S` be a scheme. Let `B` be an algebraic space over `S`. Let
`f : Hom G H` be a morphism of groupoids in algebraic spaces over `B`. Then `f`
induces a canonical 1-morphism `[f] : [U/R] ⟶ [U'/R']` of quotient stacks over
`(Sch/S)_fppf`. -/

