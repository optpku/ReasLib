/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Finite

open scoped AlgebraicGeometry

universe u

/- Lemma 31.17.1: let `π : X ⟶ Y` be a finite morphism of schemes and let `ℒ` be an
invertible `𝒪_X`-module. For every point `y : Y`, there is an open neighborhood `V` of `y`
such that `ℒ` restricted to `π⁻¹(V)` is trivial. -/

