/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtalePushforward
import StacksCheckRecall

/-!
# Lemma 61.23.1

For a quasi-compact quasi-separated morphism of schemes, pushforward along
`f` commutes with `ε⁻¹` from the small étale site to the small pro-étale site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProEt

universe u

/- Lemma 61.23.1 (1): for every sheaf of sets, the canonical comparison between
étale pushforward followed by comparison inverse image and pro-étale pushforward
after comparison inverse image is an isomorphism. -/

/- Lemma 61.23.1 (2): for every abelian étale sheaf embedded in degree zero,
the corresponding canonical comparison of bounded-below derived pushforwards
is an isomorphism. -/

