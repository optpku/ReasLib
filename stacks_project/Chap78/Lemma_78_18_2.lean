/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.InvariantOpen

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 78.18.2: for a groupoid in algebraic spaces over `B`, open source and
target maps make `s(t⁻¹(W))` invariant for every open `W`. If both maps are also
quasi-compact, the object space has a small Zariski covering by invariant
quasi-compact open subspaces. -/

