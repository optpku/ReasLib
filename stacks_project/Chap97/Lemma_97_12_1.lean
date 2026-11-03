/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Square
import StacksCheckRecall

/-!
# Lemma 97.12.1

A 2-commutative square of stacks in groupoids over `(Sch/S)_fppf` induces a
canonical 1-morphism of finite Hilbert stacks, compatible with the forgetful
1-morphisms of Equation 95.18.2.1.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FiniteHilbertStack
open StackOver.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

/- Lemma 97.12.1 (1): a 2-commutative square of stacks in groupoids over
`(Sch/S)_fppf` with 2-isomorphism `γ : F' ≫ H ≅ G ≫ F` induces a canonical
1-morphism `H_d(𝒳'/𝒴') ⟶ H_d(𝒳/𝒴)`. -/

/- Lemma 97.12.1 (2): the induced 1-morphism is compatible with the forgetful
1-morphisms `H_d(𝒳/𝒴) ⟶ H_d` of Equation 95.18.2.1. -/

/- Lemma 97.12.1 (3): the induced 1-morphism is compatible with the forgetful
1-morphisms `H_d(𝒳/𝒴) ⟶ H_d(𝒳)` of Equation 95.18.2.1. -/

/- Lemma 97.12.1 (4): the induced 1-morphism is compatible with the forgetful
1-morphisms `H_d(𝒳/𝒴) ⟶ 𝒴` of Equation 95.18.2.1. -/

