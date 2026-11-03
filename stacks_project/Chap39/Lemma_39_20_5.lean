/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/- Lemma 39.20.5 (1): restriction along `g : U' ⟶ U` induces an injective map from
the quotient sheaf of `P.pullback g` to the quotient sheaf of `P`. -/

/- Lemma 39.20.5 (2): if the represented-sheaf map induced by `g : U' ⟶ U` is
locally surjective, then the induced map of quotient sheaves is an isomorphism. -/

/- Lemma 39.20.5 (3): if `g : U' ⟶ U` is a covering arrow for `τ`, then the induced
map of quotient sheaves is an isomorphism. -/

end AlgebraicGeometry.Scheme.PreRelation
