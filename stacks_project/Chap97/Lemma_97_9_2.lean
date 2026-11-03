/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SpaceOfSections
import StacksCheckRecall

/-!
# Spaces of sections of étale morphisms onto finite locally free schemes

If `π : Z ⟶ U` is finite locally free and `W ⟶ Z` is étale, the functor of
sections of `W_T ⟶ Z_T` is an algebraic space étale over `U`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 97.9.2. For a finite locally free morphism `Z ⟶ U` and an étale morphism
`W ⟶ Z`, the section functor is an algebraic space étale over `U`. -/

