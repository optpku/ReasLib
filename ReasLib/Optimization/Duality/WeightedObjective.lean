/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.EReal.Operations

/-!
# Weighted objectives for ordinary convex programs

`ordinaryConvexProgramWeightedObjective` adds to the base objective a finite
sum of the constraint functions multiplied by real weights. The objective and
constraint functions take extended real values. This weighted objective is
used in the adjoint formula for an ordinary convex program.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30.
-/

@[expose] public section

open scoped BigOperators

/-- The weighted objective `x ↦ f₀(x) + ∑ᵢ uᵢ* fᵢ(x)` appearing in the adjoint formula for an
ordinary convex program. -/
noncomputable def ordinaryConvexProgramWeightedObjective {m n : ℕ}
    (f0 : (Fin n → ℝ) → EReal) (f : Fin m → (Fin n → ℝ) → EReal) (uStar : Fin m → ℝ) :
    (Fin n → ℝ) → EReal :=
  fun x => f0 x + ∑ i : Fin m, (((uStar i : ℝ) : EReal) * f i x)
