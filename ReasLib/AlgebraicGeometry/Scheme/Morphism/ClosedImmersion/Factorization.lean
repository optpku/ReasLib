/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed immersions and factorization

This module re-exports Mathlib's theory of closed immersions of schemes, which are closed
embeddings on the underlying spaces and induce surjections on stalks. It includes the
identification of closed subschemes with ideal sheaves and the criterion for a morphism to
factor through a closed immersion by containment of kernel ideal sheaves.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsClosedImmersion

end AlgebraicGeometry.IsClosedImmersion
