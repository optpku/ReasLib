/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Galois
import StacksCheckRecall

@[expose] public section

universe u v w

namespace CategoryTheory

open Limits
open PreGaloisCategory

/- Lemma 58.3.7 (1): the fiber functor of a Galois category is faithful. -/

/- Lemma 58.3.7 (2): for a morphism `f : X ⟶ Y` in a Galois category,
`f` is a monomorphism exactly when `F.map f` is injective. -/

/- Lemma 58.3.7 (3): for a morphism `f : X ⟶ Y` in a Galois category,
`f` is an epimorphism exactly when `F.map f` is surjective. -/

/- Lemma 58.3.7 (4): an object `A` of a Galois category is initial exactly
when its fiber `F.obj A` is empty. -/

/- Lemma 58.3.7 (5): an object `Z` of a Galois category is final exactly
when its fiber `F.obj Z` is a singleton. -/

/- Lemma 58.3.7 (6): a morphism between connected objects of a Galois
category is an epimorphism. -/

/- Lemma 58.3.7 (7): if `X` is connected and two morphisms `a b : X ⟶ Y`
agree under `F` at one element of `F.obj X`, then they are equal. -/

/- Lemma 58.3.7 (8): a morphism between finite coproducts of connected
objects is induced by a function on the indexing types and component morphisms. -/

end CategoryTheory

end
