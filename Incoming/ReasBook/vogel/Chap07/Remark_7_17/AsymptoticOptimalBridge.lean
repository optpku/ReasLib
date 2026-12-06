/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.ParameterChoice

/-!
# Asymptotic optimality of parameter choices

A parameter sequence that is asymptotically equivalent to its benchmark is
asymptotically optimal relative to that benchmark.
-/

public section

/- vogel | Chap07.Remark_7_17 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_17.AsymptoticOptimalBridge -/
#check (_root_.ParameterChoice.IsAsymptoticallyOptimal.of_isEquivalent :
  ∀ {α αopt : ℕ → ℝ}, Asymptotics.IsEquivalent Filter.atTop α αopt →
    ParameterChoice.IsAsymptoticallyOptimal α αopt)

/-- If the parameter sequence `α` is asymptotically equivalent to the benchmark
`αopt` as `n → ∞`, then `α` is asymptotically optimal relative to `αopt`. -/
theorem parameterChoiceIsAsymptoticallyOptimalOfIsEquivalent
    {α αopt : ℕ → ℝ}
    (h : Asymptotics.IsEquivalent Filter.atTop α αopt) :
    ParameterChoice.IsAsymptoticallyOptimal α αopt :=
  _root_.ParameterChoice.IsAsymptoticallyOptimal.of_isEquivalent h
