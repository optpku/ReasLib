/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.CohomologicalDimension
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Lemma 36.4.1 (1): derived pushforward along a quasi-compact and quasi-separated
morphism of schemes preserves quasi-coherent cohomology. -/

/- Lemma 36.4.1 (2): over a quasi-compact base, derived pushforward along a
quasi-compact and quasi-separated morphism has a uniform upper cohomological bound on
objects whose positive cohomology vanishes. -/

/- Lemma 36.4.1 (3): the upper cohomological bound for derived pushforward can be
chosen uniformly after every base change. -/

end AlgebraicGeometry.Scheme.DerivedQCoh
