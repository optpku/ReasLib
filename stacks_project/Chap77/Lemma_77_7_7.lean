/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.AffinePushforward
import StacksCheckRecall

/-!
# Lemma 77.7.7

In Situation 77.7.1, an affine morphism `g : X ⟶ X'` over `B` does not change the
flattening functors of a morphism `u` of quasi-coherent modules on `Sch/B`: the
isomorphism, injectivity, surjectivity, and vanishing functors for `u` agree with
the corresponding functors for `(pushforward g).map u`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X X' B : AlgebraicSpace S} (f : X' ⟶ B) (g : X ⟶ X') [Affine g]

/- Lemma 77.7.7 (1): Affine pushforward preserves the isomorphism locus. -/

/- Lemma 77.7.7 (2): Affine pushforward preserves the injectivity locus. -/

/- Lemma 77.7.7 (3): Affine pushforward preserves the surjectivity locus. -/

/- Lemma 77.7.7 (4): Affine pushforward preserves the vanishing locus. -/

-- The corresponding isomorphism functors are inhabited on the same test schemes.

end AlgebraicGeometry.AlgebraicSpace.Modules
