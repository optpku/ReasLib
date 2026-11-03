/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.FlatCoefficients

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Hom
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

/- Lemma 36.30.4 (1): the derived pushforward of a perfect complex along a flat, proper
morphism of finite presentation is perfect. -/

/- Lemma 36.30.4 (2): for a perfect complex and any cartesian base-change square, the
canonical derived base-change component for its pushforward is invertible. -/

/- Lemma 36.30.4 (3): if `G` is a finitely presented `𝒪_X`-module flat over `S`, its
degree-zero derived pushforward along a proper morphism of finite presentation is perfect. -/

/- Lemma 36.30.4 (4): for a finitely presented `𝒪_X`-module flat over `S` and any
cartesian base-change square, the canonical base-change component for its degree-zero
derived pushforward is invertible. -/

