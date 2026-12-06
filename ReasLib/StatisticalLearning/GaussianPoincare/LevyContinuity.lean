/-
Copyright (c) 2024 Thomas Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Thomas Zhu, Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The Lévy continuity theorem

On a finite-dimensional real inner product space with its Borel measurable structure,
a sequence of probability measures converges weakly to a specified probability measure
if and only if its characteristic functions converge pointwise to that measure's
characteristic function. A pointwise limit continuous at zero also implies tightness
of the sequence.

The imports also provide tightness criteria using limsups of norm and projected tails,
moment comparisons for finite measures, and continuity and differentiability results
for characteristic functions.

## Attribution

The original development drew on `Clt/MomentGenerating.lean`, `Clt/Tight.lean`, and
`Clt/Inversion.lean` from Rémy Degenne's CLT project.
-/
