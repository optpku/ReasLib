/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Etale
import StacksCheckRecall

/-!
# Lemma 97.12.3

In the identity-base specialization of Lemma 97.12.1, an étale (optionally
surjective) 1-morphism `G` induces an étale (optionally surjective) 1-morphism
of finite Hilbert stacks of positive degree.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FiniteHilbertStack
open scoped Bicategory

universe u

/- Lemma 97.12.3 (1): in the situation of Lemma 97.12.1 with `𝒴' = 𝒴` and
`H = 𝟙 𝒴`, if `G` is representable by algebraic spaces and étale, then the
induced 1-morphism `H_d(𝒳'/𝒴) ⟶ H_d(𝒳/𝒴)` is representable by algebraic
spaces and étale. -/

/- Lemma 97.12.3 (2): in the same situation, if `G` is also surjective, then
the induced 1-morphism `H_d(𝒳'/𝒴) ⟶ H_d(𝒳/𝒴)` is surjective. -/

