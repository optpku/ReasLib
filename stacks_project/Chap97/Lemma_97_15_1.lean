/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.LciOpenImmersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FiniteHilbertStack
open scoped Bicategory

universe u

/- Lemma 97.15.1: Let `S` be a scheme. Fix a 1-morphism `F : 𝒳 ⟶ 𝒴`
of stacks in groupoids over `(Sch/S)_fppf`. Assume `F` is representable by
algebraic spaces, flat, and locally of finite presentation. Then
`H_{d,lci}(𝒳/𝒴)` is a stack in groupoids and the inclusion functor
`H_{d,lci}(𝒳/𝒴) ⟶ H_d(𝒳/𝒴)` is representable and an open immersion. -/

