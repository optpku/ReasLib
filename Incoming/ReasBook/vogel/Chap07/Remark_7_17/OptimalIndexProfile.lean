/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Asymptotics

/-!
# Real profile of the optimal TSVD truncation index

The real-valued profile in equation (7.63) has the optimal truncation index as
its natural floor. For positive `b`, `c`, and `σ` and exponents `p, q > 1`,
the profile tends to positive infinity and taking its natural floor preserves
asymptotic equivalence.
-/

#check (_root_.TsvdEstimation.optimalIndexProfile : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.TsvdEstimation.optimalIndexProfile_def :
  ∀ (b c p q σ : ℝ) (n : ℕ),
    _root_.TsvdEstimation.optimalIndexProfile b c p q σ n =
      ((b * c) ^ (1 / (p + q))) * (((σ ^ 2) / (n : ℝ)) ^ (-(1 / (p + q)))))

#check (_root_.TsvdEstimation.optimalIndexProfile_tendstoAtTop :
  ∀ (b c p q σ : ℝ),
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    Filter.Tendsto (_root_.TsvdEstimation.optimalIndexProfile b c p q σ)
      Filter.atTop Filter.atTop)

/- vogel | Chap07.Remark_7_17 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_17.OptimalIndexProfile -/
#check (_root_.TsvdEstimation.optimalIndexCast_isEquivalent_profile :
  ∀ (b c p q σ : ℝ),
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (_root_.TsvdEstimation.optimalIndex b c p q σ n : ℝ))
      (_root_.TsvdEstimation.optimalIndexProfile b c p q σ))
