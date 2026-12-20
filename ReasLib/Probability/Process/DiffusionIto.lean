/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import ReasLib.Probability.Process.Modification

/-!
# The scalar Itô formula as a process identity

`SatisfiesScalarItoFormula` expresses the increment `F (Y t) - F (Y 0)` as a
supplied process term `N t` plus the time integral of
`F′(Y) b + (1/2) F″(Y) σ²`. The equality is almost sure at each deterministic
time, in the sense of modifications.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- At each deterministic time `t`, the increment `F (Y t) - F (Y 0)` agrees almost surely
with the supplied term `N t` plus the time integral of `F′(Y) b + (1/2) F″(Y) σ²`
over `[0, t]`. -/
abbrev SatisfiesScalarItoFormula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℝ → ℝ) (σ b Y N : NNReal → Ω → ℝ) : Prop :=
  AreModifications μ
    (fun t ω ↦ F (Y t ω) - F (Y 0 ω))
    (fun t ω ↦
      N t ω +
        ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
          deriv F (Y s.toNNReal ω) * b s.toNNReal ω +
            ((1 : ℝ) / 2) *
              iteratedDeriv 2 F (Y s.toNNReal ω) * (σ s.toNNReal ω) ^ 2)

end ProbabilityTheory
