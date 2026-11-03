/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Stack
import StacksCheckRecall

/-!
# 2-fibre products with a stack along a representable morphism

If a 1-morphism of groupoid fibrations over `(Sch/S)_fppf` is representable by
algebraic spaces, then 2-fibre product against a stack in groupoids remains a
stack in groupoids.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

/- Lemma 94.9.11: let `S` be a scheme contained in `Sch_fppf`. Let
`f : X ⟶ Z` and `g : Y ⟶ Z` be 1-morphisms of categories fibred in groupoids
over `(Sch/S)_fppf`. If `f` is representable by algebraic spaces and `Y` is a
stack in groupoids, then the 2-fibre product `TwoFibreProduct.apex f g` is a
stack in groupoids. -/

/- If `f : X ⟶ Y` is representable by algebraic spaces and `Y` is a stack in
groupoids over `(Sch/S)_fppf`, then `X` is a stack in groupoids. -/

end AlgebraicGeometry
