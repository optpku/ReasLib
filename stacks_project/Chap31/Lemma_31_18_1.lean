/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.BaseChange
import StacksCheckRecall

/-!
# Lemma 31.18.1

Base change of relative effective Cartier divisors.

@stack 056Q
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 31.18.1: An effective Cartier divisor flat over the base remains effective Cartier after
arbitrary base change. -/

