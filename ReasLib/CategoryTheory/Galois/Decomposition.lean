/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Galois.Decomposition

/-!
# Decomposition into connected components in Galois categories

This module re-exports Mathlib's finite coproduct decomposition of an object of a
Galois category into connected components. It also exports the characterization
of the component of a fiber element up to isomorphism and the existence of a
Galois object `A` with a chosen point in its fiber whose evaluation map identifies
morphisms `A ⟶ X` with the fiber of `X`.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

namespace PreGaloisCategory

end PreGaloisCategory

end CategoryTheory

end
