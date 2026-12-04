/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Immersions of schemes

This module re-exports Mathlib's theory of immersions, which are locally closed
embeddings with surjective maps on stalks. The theory includes locality on the
target and factorization as a closed immersion followed by an open immersion.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsImmersion

end AlgebraicGeometry.IsImmersion
