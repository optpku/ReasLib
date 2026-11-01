import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators Gradient

noncomputable section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/- Proposition 5.8 is `source-facing`: it records the Chapter 5 smoothness statement for the
concrete log-sum-exp function on Euclidean `ℝ^n`. The smoothness owner is already
`is_l_smooth_on` from Definition 5.1, while the function owner is already Chapter 4's
`log_sum_exp_function : (Fin n → ℝ) → EReal`. This file therefore keeps only the Euclidean
smoothness statement as a `bridge/view` to that earlier owner. -/

private abbrev source0_softmaxVec (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (softmax_point x.ofLp)

/- Helper for Proposition 5.8: every softmax coordinate lies in `[0, 1]`. -/
