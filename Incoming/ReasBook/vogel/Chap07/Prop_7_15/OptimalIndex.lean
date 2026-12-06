/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.TruncationIndex

/-!
# Vogel's TSVD benchmark truncation index

This module records the benchmark index in equation (7.63) and its pointwise floor formula.
-/

/- vogel | Chap07.Prop_7_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_15.OptimalIndex
The explicit TSVD benchmark truncation-index sequence from equation (7.63).
-/
#check (_root_.TsvdEstimation.optimalIndex : ∀ (b c p q σ : ℝ), ℕ → ℕ)

#check (_root_.TsvdEstimation.optimalIndex_def :
  ∀ (b c p q σ : ℝ) (n : ℕ),
    _root_.TsvdEstimation.optimalIndex b c p q σ n =
      Nat.floor
        (((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q))))))
