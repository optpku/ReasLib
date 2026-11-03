/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/- Lemma 75.6.1 (1): derived pushforward along a quasi-compact and quasi-separated
morphism of algebraic spaces preserves quasi-coherent cohomology. -/

/- Lemma 75.6.1 (2): over a quasi-compact base, derived pushforward along a
quasi-compact and quasi-separated morphism has a uniform upper cohomological bound on
objects whose positive cohomology vanishes. -/

/- Lemma 75.6.1 (3): the upper cohomological bound for derived pushforward can be
chosen uniformly after every base change. -/

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
