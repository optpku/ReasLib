/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark

/-!
# TSVD optimal filter parameter

The TSVD filter threshold comes from the optimal truncation index in (7.63).
Its power-law benchmark and asymptotic coefficient are given in (7.65).
-/

/- The explicit TSVD asymptotic constant `C₂^TSVD` from (7.65). -/
#check (_root_.TsvdEstimation.parameterConstant : ℝ → ℝ → ℝ → ℝ → ℝ)

/- The defining closed form for the coefficient. -/
#check (_root_.TsvdEstimation.parameterConstant_def : ∀ (b c p q : ℝ),
  _root_.TsvdEstimation.parameterConstant b c p q = (c ^ q / b ^ p) ^ (1 / (p + q)))

/- The explicit TSVD filter-parameter benchmark sequence from (7.65). -/
#check (_root_.TsvdEstimation.parameterBenchmark : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

/- The defining pointwise formula for the benchmark sequence. -/
#check (_root_.TsvdEstimation.parameterBenchmark_def : ∀ (b c p q σ : ℝ) (n : ℕ),
  _root_.TsvdEstimation.parameterBenchmark b c p q σ n =
    _root_.TsvdEstimation.parameterConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))))

/- vogel | Chap07.Remark_7_17 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_17.OptimalParameter
The explicit TSVD filter-parameter sequence derived from the optimal truncation index (7.63).
-/
#check (_root_.TsvdEstimation.optimalFilterParameter : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

/- The defining pointwise formula for the filter threshold. -/
#check (_root_.TsvdEstimation.optimalFilterParameter_def : ∀ (b c p q σ : ℝ) (n : ℕ),
  _root_.TsvdEstimation.optimalFilterParameter b c p q σ n =
    c * ((_root_.TsvdEstimation.optimalIndex b c p q σ n : ℝ) ^ (-p)))
