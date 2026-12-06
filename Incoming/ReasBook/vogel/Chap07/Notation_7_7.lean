/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Optimality.OptimalFamily
public import ReasLib.Analysis.InverseProblems.TSVD.EstimationObjective
public import ReasLib.Analysis.InverseProblems.Nullspace
public import ReasLib.Analysis.InverseProblems.NoiseAmplification

/-!
# Expected optimal parameter families

Expected estimation, prediction, and method-selection objectives each define
optimal parameter families by pointwise minimization on a common admissible set.
-/

universe u

/- vogel | Chap07.Notation_7_7 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Notation_7_7

Notation 7.7-extra-1 (1). For a fixed regularization method and admissible
parameter set `S`, the expected estimation-optimal parameter family `αₑ`
consists exactly of the families whose `n`th term minimizes the `n`th expected
estimation objective on `S`. -/
#check (_root_.ParameterChoice.isOptimalParameterFamily_const_iff :
  ∀ {τ : Type u} (expectedEstimationObjective : ℕ → τ → ℝ) (S : Set τ) (alphaE : ℕ → τ),
    ParameterChoice.IsOptimalParameterFamily expectedEstimationObjective (fun _ ↦ S) alphaE ↔
      ∀ n, IsMinOn (expectedEstimationObjective n) S (alphaE n))

/- Notation 7.7-extra-1 (2). For a fixed regularization method and admissible
parameter set `S`, the expected prediction-optimal parameter family `αₚ`
consists exactly of the families whose `n`th term minimizes the `n`th expected
prediction objective on `S`. -/
#check (_root_.ParameterChoice.isOptimalParameterFamily_const_iff :
  ∀ {τ : Type u} (expectedPredictionObjective : ℕ → τ → ℝ) (S : Set τ) (alphaP : ℕ → τ),
    ParameterChoice.IsOptimalParameterFamily expectedPredictionObjective (fun _ ↦ S) alphaP ↔
      ∀ n, IsMinOn (expectedPredictionObjective n) S (alphaP n))

/- Notation 7.7-extra-1 (3). For a fixed regularization method and admissible
parameter set `S`, the expected parameter family `α` selected by a particular
method consists exactly of the families whose `n`th term minimizes the `n`th
expected selection objective on `S`; for example, `α_V` is obtained by taking
the expected GCV objective as the selection objective. -/
#check (_root_.ParameterChoice.isOptimalParameterFamily_const_iff :
  ∀ {τ : Type u} (selectionObjective : ℕ → τ → ℝ) (S : Set τ) (alpha : ℕ → τ),
    ParameterChoice.IsOptimalParameterFamily selectionObjective (fun _ ↦ S) alpha ↔
      ∀ n, IsMinOn (selectionObjective n) S (alpha n))
