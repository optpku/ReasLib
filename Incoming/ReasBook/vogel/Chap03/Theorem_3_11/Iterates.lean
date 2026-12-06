/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.Newton.Step
public import ReasLib.Optimization.Algorithms.Newton.LocalConvergence
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Newton iterate sequences and convergence constant

This module records the pointwise Newton step condition for an iterate sequence and the
scalar convergence constant determined by a Hessian Lipschitz constant and a spectral bound.
-/

section
universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- vogel | Chap03.Theorem_3_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Theorem_3_11.Iterates -/
#check (_root_.Newton.IsIterateSequence : (H → ℝ) → (ℕ → H) → Prop)

#check (_root_.Newton.isIterateSequence_iff : ∀ (J : H → ℝ) (f : ℕ → H),
  _root_.Newton.IsIterateSequence J f ↔
    ∀ v : ℕ, _root_.Newton.IsStep J (f v) (f (v + 1) - f v))

end

#check (_root_.Newton.convergenceConstant : NNReal → ℝ → ℝ)

#check (_root_.Newton.convergenceConstant_eq : ∀ (K : NNReal) (μ : ℝ),
  _root_.Newton.convergenceConstant K μ = (K : ℝ) / μ)
