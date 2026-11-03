/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact.Surjective
import StacksCheckRecall

/-!
# Cancellation of quasi-compactness along a surjection of algebraic stacks

If a morphism of algebraic stacks is surjective and a 2-isomorphic hypotenuse
(or the strict composite) is quasi-compact, then the second factor is
quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.QuasiCompact

/- Lemma 101.7.6: Let `f : X ⟶ Y`, `p : X ⟶ Z`, and `q : Y ⟶ Z` be a
2-commutative triangle of morphisms of algebraic stacks. If `f` is surjective
and `p` is quasi-compact, then `q` is quasi-compact. The reusable form
identifies the hypotenuse `p` with the composite `f ≫ q` up to a
2-isomorphism. -/

end AlgebraicGeometry.AlgebraicStack.QuasiCompact
