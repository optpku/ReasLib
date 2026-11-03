/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.BaseChange.HorizontalComposition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.BaseChange

noncomputable section

universe u

/- Lemma 86.4.3: for horizontally adjacent cartesian squares of quasi-compact
quasi-separated algebraic spaces over a scheme, with the two indicated pairs Tor
independent, the canonical twisted base-change maps compose to the canonical map
for the outer rectangle, through the canonical derived-pullback composition maps. -/

