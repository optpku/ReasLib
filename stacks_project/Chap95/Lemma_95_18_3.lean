/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Faithful
import StacksCheckRecall

/-!
# Lemma 95.18.3

The forgetful 1-morphism `ℋ_d(𝒳/𝒴) ⟶ ℋ_d(𝒳)` of stacks in groupoids over
`(Sch/S)_fppf` is faithful for `d ≥ 1`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open StackOver.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

/- Lemma 95.18.3: the forgetful 1-morphism `ℋ_d(𝒳/𝒴) ⟶ ℋ_d(𝒳)` of stacks in
groupoids over `(Sch/S)_fppf` is faithful. -/

/- The forgetful 1-morphism `ℋ_d(𝒳/𝒴) ⟶ ℋ_d(𝒳)` is faithful on fibre categories. -/

end AlgebraicGeometry.FiniteHilbertStack
