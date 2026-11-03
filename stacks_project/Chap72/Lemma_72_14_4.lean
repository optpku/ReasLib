/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Invertible.Sections

/-!
# Lemma 72.14.4

An invertible module on a proper integral algebraic space over a field is trivial
when both it and its inverse have a nonzero global section.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory CommRingCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 72.14.4: let `k` be a field and let `X` be a proper integral algebraic space
over `k`. Let `L` be an invertible
`𝒪_X`-module. If `H⁰(X, L)` and `H⁰(X, L^{⊗-1})` are both nonzero, then `L ≅ 𝒪_X`. -/

/- The morphism `𝒪_X ⟶ L` associated to a nonzero global section is an isomorphism
when `L` is invertible on a proper integral algebraic space over a field and the inverse
also has a nonzero global section. -/

end AlgebraicGeometry.AlgebraicSpace
