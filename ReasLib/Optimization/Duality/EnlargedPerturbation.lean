/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Conjugate.Sum
import Mathlib.Data.Real.Basic

/-!
# Parameters for enlarged perturbations

An enlarged perturbation of a constrained convex program records scalar changes to the
constraint bounds, a translation of the objective argument, and an independent
translation of each constraint argument. The dual parameter records the corresponding
scalar multipliers and vectors dual to those translations. Both parameter spaces
have a distinguished zero element.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30.
-/

/-- A perturbation parameter for the enlarged-perturbation program, consisting of the scalar
constraint perturbation `u`, the translation `x₀`, and the translations `xᵢ` for the constraint
functions. -/
structure EnlargedPerturbationParameter (m n : ℕ) where
  u : Fin m → ℝ
  x0 : Fin n → ℝ
  xShift : Fin m → Fin n → ℝ

/-- A dual perturbation parameter for the enlarged-perturbation program, consisting of the dual
vector `u*` and the dual translations `x₀*`, `xᵢ*`. -/
structure EnlargedPerturbationDualParameter (m n : ℕ) where
  uStar : Fin m → ℝ
  x0Star : Fin n → ℝ
  xShiftStar : Fin m → Fin n → ℝ

/-- The enlarged perturbation parameter with zero scalar perturbations and zero objective and
constraint translations. -/
def EnlargedPerturbationParameter.zero (m n : ℕ) : EnlargedPerturbationParameter m n :=
  { u := fun _ => 0
    x0 := fun _ => 0
    xShift := fun _ _ => 0 }

/-- The enlarged dual perturbation parameter with all multiplier and translation coordinates
equal to zero. -/
def EnlargedPerturbationDualParameter.zero (m n : ℕ) : EnlargedPerturbationDualParameter m n :=
  { uStar := fun _ => 0
    x0Star := fun _ => 0
    xShiftStar := fun _ _ => 0 }
