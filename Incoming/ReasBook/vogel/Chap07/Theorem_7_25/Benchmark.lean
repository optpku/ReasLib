/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark

/-!
# TSVD discrepancy-principle benchmark

This source bridge records the coefficient and benchmark sequence in Vogel's
equation (7.89), along with their defining formulas.
-/

#check (_root_.TsvdDiscrepancy.indexConstant : ℝ → ℝ → ℝ → ℝ → ℝ)

#check (_root_.TsvdDiscrepancy.indexConstant_def :
  ∀ (b c p q : ℝ),
    _root_.TsvdDiscrepancy.indexConstant b c p q =
      ((b * c) / (p + q - 1)) ^ (1 / (p + q)))

#check (_root_.TsvdDiscrepancy.indexBenchmark : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

/- vogel | Chap07.Theorem_7_25 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_25.Benchmark
The defining pointwise formula for the discrepancy-principle benchmark in equation (7.89).
-/
#check (_root_.TsvdDiscrepancy.indexBenchmark_def :
  ∀ (b c p q σ : ℝ) (n : ℕ),
    _root_.TsvdDiscrepancy.indexBenchmark b c p q σ n =
      _root_.TsvdDiscrepancy.indexConstant b c p q *
        (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))))
