/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.BaseChange
import StacksCheckRecall

open AlgebraicGeometry

universe u

/- Lemma 31.9.1: for every morphism of schemes `f : T ⟶ S` and every finite-type
quasi-coherent `S`-module `ℱ`, pullback of the `i`th Fitting ideal sheaf is the `i`th
Fitting ideal sheaf of `(Scheme.Modules.pullback f).obj ℱ`. -/

