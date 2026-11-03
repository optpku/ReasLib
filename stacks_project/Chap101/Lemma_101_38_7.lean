/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SchemeTheoreticImage.PartialSection
import StacksCheckRecall

/-!
# Scheme-theoretic image of a partial section of algebraic stacks

A section of a separated morphism of algebraic stacks, representable by
algebraic spaces, over a quasi-compact open immersion has scheme-theoretic
image mapping isomorphically to the target over that open.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsSchemeTheoreticImage

/- Lemma 101.38.7: Let `f : X ⟶ Y` be a morphism of algebraic stacks which is
representable by algebraic spaces and separated. Let `ιV : V ⟶ Y` be a
quasi-compact open immersion, and let `s : V ⟶ X` be a section of `f` over
`V`. If `ι : Y' ⟶ X` is a scheme-theoretic image of `s`, then `Y' ⟶ Y` is an
isomorphism over `V`. -/

end AlgebraicGeometry.AlgebraicStack.IsSchemeTheoreticImage
