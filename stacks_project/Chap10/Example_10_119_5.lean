/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Example_10_119_5.AdjoinedCompletion
public import stacks_project.Chap10.Example_10_119_5.CoefficientFractionField

/-!
# A DVR Whose Finite Overring Has Nonreduced Completion

Let `k` be a field of positive characteristic `p` and infinite degree over `k^p`. The ring of
power series whose coefficients generate a finite extension of `k^p` is a discrete valuation ring
with completion `k[[x]]`. Adjoining any power series outside that ring produces a one-dimensional
Noetherian local domain with nonreduced completion.

@stack 00PB
-/

@[expose] public section

noncomputable section

universe u

open PowerSeries IsLocalRing AdicCompletion
open scoped PthPowerSubfield

namespace PowerSeries.FinitePthPowerCoefficients

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [ExpChar k p]

local notation "A" => finitePthPowerCoefficientSubring k p

namespace Adjoin

variable (f : PowerSeries k)

local notation "R" => finitePthPowerCoefficientAdjoinSubring k p f

end Adjoin

end PowerSeries.FinitePthPowerCoefficients

