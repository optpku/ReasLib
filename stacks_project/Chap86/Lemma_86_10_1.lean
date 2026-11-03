/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.SchemePushforward

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/- Lemma 86.10.1: let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
quasi-compact and quasi-separated algebraic spaces over `S`. Assume `X` and `Y`
are representable, and let `f0 : X0 ⟶ Y0` be a morphism of schemes representing
`f`. Let `a` be a right adjoint of `Rf_*` from Lemma 86.3.1, and let `a0` be a
right adjoint of `Rf_*` from Duality for Schemes, Lemma 48.3.1. Then the square
commutes under the canonical equivalences of Derived Categories of Spaces,
Lemma 071Q: `a0 ⋙ schemeToSpaceDerived X0` is naturally isomorphic to
`schemeToSpaceDerived Y0 ⋙ a`. This follows from uniqueness of adjoints and the
compatibilities of Derived Categories of Spaces, Remark 75.6.3. -/

/- Objectwise form of the comparison of right adjoints of derived pushforward along a
representing morphism of schemes. -/

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
