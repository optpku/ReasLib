/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Vanishing
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 32.19.2 (1): if `f : X ⟶ Y` is proper and its scheme-theoretic fiber over `y`
has dimension `d`, then the stalk at `y` of `R^i f_* ℱ` vanishes for every quasicoherent
`X`-module `ℱ` and every `i > d`. -/

/- Lemma 32.19.2 (2): under the same hypotheses, one affine open neighborhood `V` of `y`
exists such that the restricted morphism `f ∣_ V` has quasi-compact and quasi-separated source
and target, its quasicoherent higher direct images vanish above `d` after arbitrary cartesian
base change, its degree-`d` higher direct image satisfies the projection formula, and formation
of that higher direct image commutes with every further cartesian base change. -/

