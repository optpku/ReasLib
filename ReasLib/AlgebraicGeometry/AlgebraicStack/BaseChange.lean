/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Bicategory
public import ReasLib.CategoryTheory.Fibered.Groupoids.Pullback.Pseudofunctor.Construction

/-!
# Change of base of algebraic stacks

A morphism `g : S ⟶ S'` of schemes induces the localization functor
`j = Over.map g : Over S ⥤ Over S'`. The change of base of an algebraic stack
`X'` over `S'` is the pullback of the groupoid fibration `X'` along `j`. Its
total category is the 2-fibre product
`(Sch/S)_fppf ×_{(Sch/S')_fppf} X'`, and its structure morphism is the first
projection to `(Sch/S)_fppf`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicStack

end AlgebraicStack

namespace AlgebraicStacks

end AlgebraicStacks

end AlgebraicGeometry
