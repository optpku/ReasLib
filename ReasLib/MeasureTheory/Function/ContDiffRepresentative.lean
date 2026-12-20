/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Smooth representatives of real `L²` classes

A real `L²` class under a measure on `ℝ` admits a smooth representative on a set
if it is realized by a function that is infinitely differentiable on that set.
-/

public section

open scoped ContDiff

namespace MeasureTheory.Lp

/-- An `L²` class has a `C^∞` representative on `s` when some representative `g` belongs to the
class and is infinitely differentiable, `ContDiffOn ℝ ∞`, on `s`. -/
@[expose] def HasContDiffRepresentativeOn (μ : Measure ℝ) (s : Set ℝ)
    (f : Lp ℝ 2 μ) : Prop :=
  ∃ g : ℝ → ℝ, ∃ h_mem : MemLp g 2 μ,
    h_mem.toLp g = f ∧ ContDiffOn ℝ ∞ g s

/-- Membership in `HasContDiffRepresentativeOn` is exactly the existence of a
smooth representative realizing the given `L²` class. -/
theorem hasContDiffRepresentativeOn_iff (μ : Measure ℝ) (s : Set ℝ)
    (f : Lp ℝ 2 μ) :
    HasContDiffRepresentativeOn μ s f ↔
      ∃ g : ℝ → ℝ, ∃ h_mem : MemLp g 2 μ,
        h_mem.toLp g = f ∧ ContDiffOn ℝ ∞ g s := Iff.rfl

end MeasureTheory.Lp
