/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Yoneda

/-!
# The Yoneda and co-Yoneda embeddings

This module re-exports Mathlib’s Yoneda theory, including the fully faithful
embeddings into presheaves and copresheaves and their universe-lifted variants.
The Yoneda lemma identifies natural transformations from a representable
presheaf with elements of the target presheaf at the representing object.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace Yoneda

variable {C : Type u} [Category.{v} C]

end Yoneda

end CategoryTheory
