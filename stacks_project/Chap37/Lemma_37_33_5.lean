/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.DescentLocus.Cohomology
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 37.33.5: let `X' ⟶ X` be a morphism over `S`, with both structure maps flat,
proper, and finitely presented and satisfying the base-change structure-sheaf condition from
`Lemma 37.33.1`. For an invertible module `L` on `X`, suppose `j : Z ⟶ S` and
`j' : Z' ⟶ S` represent the descent loci of `L` and its pullback, and `i : Z ⟶ Z'` is their
inclusion over `S`. If `s` lies in `Z` and the canonical map
`H¹(X_s, 𝒪) ⟶ H¹(X'_s, 𝒪)` is injective, then `i` is an isomorphism over an open
neighborhood of `s`. -/

end AlgebraicGeometry.Scheme.Modules
