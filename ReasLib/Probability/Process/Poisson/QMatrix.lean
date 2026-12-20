/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Defs
public import ReasLib.Probability.Process.Markov.QMatrix
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Q-matrix of the Poisson process

For rate `α`, the generator on the natural numbers assigns rate `α` to the
jump from `x` to `x + 1`, has diagonal entry `-α`, and vanishes at all other
entries. The off-diagonal rates are nonnegative and every row sums to zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

namespace ProbabilityTheory

/-- The Q-matrix of the Poisson process on `ℕ` with rate `α` has jump rate `α`
from `x` to `x + 1`, diagonal entry `-α`, and all other entries zero. -/
@[expose] def poissonQMatrix (α : NNReal) : ℕ → ℕ → ℝ :=
  fun x y ↦ if y = x + 1 then (α : ℝ) else if y = x then -(α : ℝ) else 0

/-- Each Poisson-process Q-matrix entry is the rate times the difference of the
successor and diagonal indicators, `q(x,y) = α (𝟙_{ {y = x + 1} } - 𝟙_{ {y = x} })`. -/
theorem poissonQMatrix_apply (α : NNReal) (x y : ℕ) :
    poissonQMatrix α x y =
      (α : ℝ) * ((if y = x + 1 then (1 : ℝ) else 0) - (if y = x then (1 : ℝ) else 0)) := by
  by_cases hsucc : y = x + 1
  · subst y
    simp [poissonQMatrix]
  · by_cases hself : y = x
    · subst y
      simp [poissonQMatrix]
    · simp [poissonQMatrix, hsucc, hself]

/-- On the diagonal, the Poisson-process Q-matrix has value `-α`. -/
theorem poissonQMatrix_self (α : NNReal) (x : ℕ) :
    poissonQMatrix α x x = -(α : ℝ) := by
  simp [poissonQMatrix]

/-- The successor column `x + 1` is the only off-diagonal location in row `x`
of the Poisson-process Q-matrix that can be nonzero. Its value is `α`. -/
theorem poissonQMatrix_succ (α : NNReal) (x : ℕ) :
    poissonQMatrix α x (x + 1) = (α : ℝ) := by
  simp [poissonQMatrix]

/-- The Poisson-process generator has nonnegative off-diagonal entries and
unconditional row sums zero. Each row is the difference of two singleton
series with the same total mass. -/
instance instIsQMatrixPoissonQMatrix (α : NNReal) : IsQMatrix (poissonQMatrix α) where
  offDiag_nonneg := by
    intro x y hxy
    by_cases hsucc : y = x + 1
    · simpa only [poissonQMatrix, ite_eq_left hsucc] using α.coe_nonneg
    · simp [poissonQMatrix, hsucc, Ne.symm hxy]
  row_hasSum_zero := by
    intro x
    rw [show poissonQMatrix α x =
      fun y ↦ (α : ℝ) * ((if y = x + 1 then (1 : ℝ) else 0) - (if y = x then (1 : ℝ) else 0)) by
      funext y
      exact poissonQMatrix_apply α x y]
    simpa only [sub_self, mul_zero] using
      ((hasSum_ite_eq (x + 1) (1 : ℝ)).sub (hasSum_ite_eq x (1 : ℝ))).mul_left (α : ℝ)

end ProbabilityTheory
