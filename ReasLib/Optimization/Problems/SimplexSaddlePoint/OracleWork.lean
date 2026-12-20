/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Defs
public import ReasLib.Optimization.Algorithms.OracleIteration

import Lean.Elab.Tactic.Omega

/-!
# Dense oracle work for simplex matrix games

The original first-order oracle scans the affine payoffs and uses a
maximizing row to assemble a subgradient. The entropy-smoothed oracle
normalizes the payoffs with softmax and assembles a weighted gradient.
Under the stated unit-cost convention, the smoothed work bound is at
most eight times the original bound.

The same factor bounds per-iteration work, work over a fixed number of
iterations, and arithmetic complexity at halting when all work is
charged to the oracle.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 6.
-/

@[expose] public section

namespace SimplexSaddlePointProblem

universe u v

variable {Query : Type u} {Answer : Type v}

/-- A dense arithmetic-work upper bound for one call to the original simplex matrix-game
first-order oracle on `Δ[n] × Δ[m]`, under the convention that each scalar affine update,
comparison, and vector entry write has constant cost. The bound consists of one dense scan of the
`m` affine payoffs, one maximizing-coordinate pass, and one length-`n` subgradient assembly. -/
def denseOracleWork (n m : ℕ+) : ℕ :=
  (m : ℕ) * (n : ℕ) + (m : ℕ) + (n : ℕ)

/-- A dense arithmetic-work upper bound for one call to the entropy-smoothed simplex matrix-game
first-order oracle on `Δ[n] × Δ[m]`. In addition to unit cost for scalar affine updates,
comparisons, and vector writes, each scalar `exp`, `log`, division, and normalization update
in the softmax or log-sum-exp evaluation has unit cost per coordinate. The bound consists of one
dense affine scan, one softmax or log-sum-exp normalization pass, and one dense back substitution
to assemble the averaged gradient. -/
def entropicDenseOracleWork (n m : ℕ+) : ℕ :=
  2 * (m : ℕ) * (n : ℕ) + 4 * (m : ℕ) + (n : ℕ) + 1

/-- For positive simplex dimensions, the entropy-smoothed dense oracle work bound is at most
eight times the original bound. Both models include a dense scan of the affine payoffs.
The additional softmax normalization and averaged-gradient back substitution in the smoothed
model are covered by the constant factor. -/
theorem entropicDenseOracleWork_le_eight_mul (n m : ℕ+) :
    entropicDenseOracleWork n m ≤ 8 * denseOracleWork n m := by
  have hm : 1 ≤ (m : ℕ) := Nat.succ_le_of_lt m.pos
  unfold entropicDenseOracleWork denseOracleWork
  rw [Nat.mul_assoc 2]
  omega

/-- Replacing the original dense simplex matrix-game oracle cost by the entropy-smoothed dense
oracle cost bounds the work at each iteration by eight times the original work when method
work is zero in both models. -/
theorem entropicIterationWork_le_eight_mul
    (scheme : GeneralIterativeScheme Query Answer) (n m : ℕ+) (k : ℕ) :
    scheme.iterationArithmeticWork (fun _ _ ↦ entropicDenseOracleWork n m) (fun _ ↦ 0) k ≤
      8 * scheme.iterationArithmeticWork (fun _ _ ↦ denseOracleWork n m) (fun _ ↦ 0) k := by
  simpa [GeneralIterativeScheme.iterationArithmeticWork] using
    entropicDenseOracleWork_le_eight_mul n m

/-- Over the first `N` iterations of an oracle-only scheme, the entropy-smoothed dense simplex
matrix-game oracle model costs at most eight times the original dense oracle model. -/
theorem entropicTotalWork_le_eight_mul
    (scheme : GeneralIterativeScheme Query Answer) (n m : ℕ+) (N : ℕ) :
    scheme.totalArithmeticWork (fun _ _ ↦ entropicDenseOracleWork n m) (fun _ ↦ 0) N ≤
      8 * scheme.totalArithmeticWork (fun _ _ ↦ denseOracleWork n m) (fun _ ↦ 0) N := by
  exact scheme.totalArithmeticWork_le_mul
    (fun _ _ ↦ denseOracleWork n m) (fun _ _ ↦ entropicDenseOracleWork n m)
    (fun _ ↦ 0) (fun _ ↦ 0) 8 N (fun k ↦ entropicIterationWork_le_eight_mul scheme n m k)

/-- If the original dense simplex matrix-game oracle model gives arithmetical complexity `M`,
then the entropy-smoothed dense model gives arithmetical complexity `M' ≤ 8 * M` for the same
scheme, with zero method work in both models. The bound accumulates the one-call work comparison
up to the scheme's least halting count. -/
theorem exists_entropicArithmeticComplexity_le_eight_mul
    (scheme : GeneralIterativeScheme Query Answer) (n m : ℕ+) {M : ℕ}
    (hM : scheme.IsArithmeticalComplexity (fun _ _ ↦ denseOracleWork n m) (fun _ ↦ 0) M) :
    ∃ M',
      scheme.IsArithmeticalComplexity (fun _ _ ↦ entropicDenseOracleWork n m) (fun _ ↦ 0) M' ∧
        M' ≤ 8 * M := by
  exact scheme.exists_isArithmeticalComplexity_le_mul
    (fun _ _ ↦ denseOracleWork n m) (fun _ _ ↦ entropicDenseOracleWork n m)
    (fun _ ↦ 0) (fun _ ↦ 0) hM (fun k ↦ entropicIterationWork_le_eight_mul scheme n m k)

end SimplexSaddlePointProblem

end
