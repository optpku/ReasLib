/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Etale
import StacksCheckRecall

/-!
# Lemma 97.12.4

For positive degree, in the situation of Lemma 97.12.1, if `G` and `H` are representable by
algebraic spaces and étale, then the induced 1-morphism of finite Hilbert
stacks is representable by algebraic spaces and étale, and it is surjective
when `H` and the induced functor `𝒳' ⟶ 𝒴' ×_𝒴 𝒳` are surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FiniteHilbertStack
open scoped Bicategory

universe u

/- Lemma 97.12.4 (1): in the situation of Lemma 97.12.1, if `G` and `H` are
representable by algebraic spaces and étale, then the induced 1-morphism
`H_d(𝒳'/𝒴') ⟶ H_d(𝒳/𝒴)` is representable by algebraic spaces and étale
for positive degree. -/

/- Lemma 97.12.4 (2): in the same situation, if also `H` is surjective and the
induced functor `𝒳' ⟶ 𝒴' ×_𝒴 𝒳` is surjective, then
`H_d(𝒳'/𝒴') ⟶ H_d(𝒳/𝒴)` is surjective for positive degree. -/

