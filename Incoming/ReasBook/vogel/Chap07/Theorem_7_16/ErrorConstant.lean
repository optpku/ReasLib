/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.ErrorBenchmark

/-!
# TSVD asymptotic error constant

The coefficient `C₁^TSVD` from equation (7.64) and its closed form are
available under the names used by the expected-error and asymptotic results.
-/

public section

noncomputable section

namespace TsvdEstimation

/-- The explicit TSVD asymptotic constant `C₁^TSVD` from `(7.64)`. -/
@[expose] def errorConstant (b c p q : ℝ) : ℝ :=
  optimalErrorConstant b c p q

/-- The defining closed form for `errorConstant`. -/
theorem errorConstant_def (b c p q : ℝ) :
    errorConstant b c p q =
      ((p + q) / ((p + 1) * (q - 1))) *
        ((b ^ (p + 1) / c ^ (q - 1)) ^ (1 / (p + q))) :=
  optimalErrorConstant_def b c p q

end TsvdEstimation

#check (_root_.TsvdEstimation.optimalErrorConstant : ∀ (b c p q : ℝ), ℝ)

/- vogel | Chap07.Theorem_7_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_16.ErrorConstant
The closed form for the TSVD asymptotic constant `C₁^TSVD` in equation (7.64).
-/
#check (_root_.TsvdEstimation.optimalErrorConstant_def : ∀ (b c p q : ℝ),
  _root_.TsvdEstimation.optimalErrorConstant b c p q =
    ((p + q) / ((p + 1) * (q - 1))) *
      ((b ^ (p + 1) / c ^ (q - 1)) ^ (1 / (p + q))))
