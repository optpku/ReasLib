/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.Pullback.Sum

/-!
# Lemma 71.6.12

Pullback of effective Cartier divisors on algebraic spaces preserves sums,
whenever the pullbacks of the summands are defined.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 71.6.12. Pullback of effective Cartier divisors preserves sums whenever
the pullbacks of both summands are defined. -/

