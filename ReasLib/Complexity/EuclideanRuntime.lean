/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Nat.EuclideanAlgorithm
public import Mathlib.Data.Nat.Size
public import ReasLib.Analysis.Polynomial.BoundedByNat

/-!
# Arithmetic cost of the Euclidean algorithm

Input size is the sum of the two binary lengths. The cost model charges two
arithmetic operations per iteration and one final output step. The logarithmic
iteration bound gives a uniform linear bound in the binary input size for
this operation count.

For natural inputs with `0 < a` and `b ≤ a`, the algorithm ends at
`(Nat.gcd a b, 0)` after at most `1 + 2 * Nat.log2 a` iterations. The module
packages this correctness statement together with the iteration and cost bounds.
-/

@[expose] public section

namespace EuclideanInput

/-- The binary encoding size of `input` is the sum of the binary lengths of its two entries. -/
def encodingSize (input : EuclideanInput) : ℕ :=
  Nat.size input.a + Nat.size input.b

/-- The Euclidean-algorithm running time on `input`, measured as a fixed arithmetic-operation cost
per iteration together with one final output step. -/
def runningTime (input : EuclideanInput) : ℕ :=
  2 * input.iterationCount + 1

/-- Expanding `input.encodingSize` gives the sum `Nat.size input.a + Nat.size input.b`. -/
theorem encodingSize_eq (input : EuclideanInput) :
    input.encodingSize = Nat.size input.a + Nat.size input.b := by
  -- The stated size formula is exactly the defining equation of `encodingSize`.
  rfl

/-- Expanding `input.runningTime` gives the fixed-cost arithmetic-operation count
`2 * input.iterationCount + 1`. -/
theorem runningTime_def (input : EuclideanInput) :
    input.runningTime = 2 * input.iterationCount + 1 := by
  -- The displayed cost is the defining equation of `runningTime`.
  rfl

/-- The binary logarithmic rank of the first entry is bounded by the total encoding size. -/
private theorem log2_le_encodingSize (input : EuclideanInput) :
    Nat.log2 input.a ≤ input.encodingSize := by
  -- Binary length strictly dominates the logarithm because the first entry is positive.
  have hsize_pos : 0 < Nat.size input.a := Nat.size_pos.2 input.a_pos
  have hlog_size : Nat.log2 input.a < Nat.size input.a := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_of_lt_pow' (ne_of_gt hsize_pos) (Nat.lt_size_self input.a)
  -- The first entry's size is one summand of the complete input encoding.
  rw [encodingSize_eq]
  omega

/-- The Euclidean-algorithm loop count is polynomially bounded by the binary encoding size of the
input. -/
theorem iterationCount_polynomiallyBounded :
    Function.PolynomiallyBoundedByNat iterationCount encodingSize := by
  -- The affine polynomial `1 + 2X` dominates the logarithmic iteration bound.
  apply Function.polynomiallyBoundedByNat_iff.2
  refine ⟨Polynomial.C 1 + Polynomial.C 2 * Polynomial.X, ?_⟩
  intro input
  -- Transport the logarithmic iteration estimate through the encoding-size bound.
  have hlog_encoding := log2_le_encodingSize input
  have hlog_bound : 1 + 2 * Nat.log2 input.a ≤ 1 + 2 * input.encodingSize := by
    omega
  have hbound : iterationCount input ≤ 1 + 2 * input.encodingSize := by
    exact (iterationCount_le_log2 input).trans hlog_bound
  simpa [Polynomial.eval_add, Polynomial.eval_mul] using hbound

/-- The fixed-cost running time is bounded by an affine function of the binary encoding size. -/
private theorem runningTime_le_affine_encodingSize (input : EuclideanInput) :
    input.runningTime ≤ 3 + 4 * input.encodingSize := by
  -- The logarithmic rank is bounded by the first summand of the encoding size.
  have hlog_encoding := log2_le_encodingSize input
  -- Substitute the iteration bound into the fixed arithmetic cost and normalize.
  have hiterations := iterationCount_le_log2 input
  rw [runningTime_def]
  omega

/-- The running-time bound is expressed by evaluation of the affine polynomial `3 + 4X`. -/
private theorem runningTime_le_eval_affinePolynomial (input : EuclideanInput) :
    input.runningTime ≤
      (Polynomial.C 3 + Polynomial.C 4 * Polynomial.X).eval input.encodingSize := by
  -- Normalize the polynomial evaluation to the established affine estimate.
  simpa [Polynomial.eval_add, Polynomial.eval_mul] using
    runningTime_le_affine_encodingSize input

/-- The Euclidean-algorithm running time is polynomially bounded by the binary encoding size of the
input. -/
theorem runningTime_polynomiallyBounded :
    Function.PolynomiallyBoundedByNat runningTime encodingSize := by
  -- Substituting the loop bound into the fixed-cost model gives the affine witness `3 + 4X`.
  apply Function.polynomiallyBoundedByNat_iff.2
  refine ⟨Polynomial.C 3 + Polynomial.C 4 * Polynomial.X, ?_⟩
  -- The bridge lemma packages the witness's pointwise evaluation in the required normal form.
  exact runningTime_le_eval_affinePolynomial

/-- Evaluating the natural-coefficient polynomial `4 * X` at `n` gives `4 * n`. -/
private theorem linearRunningTimeBound_eval (n : ℕ) :
    (Polynomial.C 4 * Polynomial.X : Polynomial ℕ).eval n = 4 * n := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- One natural-coefficient polynomial in the binary encoding length `Nat.size a + Nat.size b`
bounds the arithmetic-operation count of the Euclidean algorithm for all natural inputs `a` and
`b` with `0 < a` and `b ≤ a`. -/
theorem runningTime_polynomiallyBounded_ofLE :
    ∃ p : Polynomial ℕ, ∀ a b : ℕ, ∀ ha : 0 < a, ∀ hb : b ≤ a,
      (EuclideanInput.ofLE a b ha hb).runningTime ≤ p.eval (Nat.size a + Nat.size b) := by
  -- The linear polynomial `4 * X` absorbs two operations per logarithmically many iterations.
  refine ⟨Polynomial.C 4 * Polynomial.X, ?_⟩
  intro a b ha hb
  have hcount := iterationCount_ofLE_le_log2 a b ha hb
  -- Binary length strictly dominates the base-two logarithm of a positive input.
  have hpow : 2 ^ Nat.log2 a ≤ a := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (Nat.ne_of_gt ha)
  have hlog : Nat.log2 a < Nat.size a := Nat.lt_size.mpr hpow
  rw [linearRunningTimeBound_eval, runningTime_def]
  omega

/-- For natural inputs `a` and `b` with `0 < a` and `b ≤ a`, the Euclidean algorithm terminates
at `(Nat.gcd a b, 0)` in at most `1 + 2 * Nat.log2 a` iterations, and a single polynomial in
the binary encoding length bounds its arithmetic-operation count over all such inputs. -/
theorem correctness_and_complexity :
    (∀ (a b : ℕ) (ha : 0 < a) (hb : b ≤ a),
      (EuclideanInput.ofLE a b ha hb).terminalState = (Nat.gcd a b, 0)) ∧
    (∀ (a b : ℕ) (ha : 0 < a) (hb : b ≤ a),
      (EuclideanInput.ofLE a b ha hb).iterationCount ≤ 1 + 2 * Nat.log2 a) ∧
    (∃ p : Polynomial ℕ, ∀ a b : ℕ, ∀ ha : 0 < a, ∀ hb : b ≤ a,
      (EuclideanInput.ofLE a b ha hb).runningTime ≤
        p.eval (Nat.size a + Nat.size b)) := by
  exact ⟨terminalState_ofLE_eq_gcd_zero, iterationCount_ofLE_le_log2,
    runningTime_polynomiallyBounded_ofLE⟩

end EuclideanInput

end
