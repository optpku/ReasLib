/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtendedIndicator

/-!
# Negative extended-real indicators

Negating an extended indicator gives a function that is zero on the set and negative
infinity outside it. The evaluation lemmas express both cases and give a piecewise formula.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 39.
-/

@[expose] public section

variable {α : Type*}

/-- The negative indicator of a set is zero on the set and negative infinity outside it. -/
noncomputable def negIndicatorEReal (C : Set α) : α → EReal :=
  fun x => -(extendedIndicator C x)

/-- The negative indicator vanishes on the set. -/
@[simp] theorem negIndicatorEReal_of_mem {C : Set α} {x : α} (hx : x ∈ C) :
    negIndicatorEReal C x = 0 := by
  simp [negIndicatorEReal, hx]

/-- The negative indicator is negative infinity outside the set. -/
@[simp] theorem negIndicatorEReal_of_not_mem {C : Set α} {x : α} (hx : x ∉ C) :
    negIndicatorEReal C x = ⊥ := by
  simp [negIndicatorEReal, hx]

/-- The negative indicator is the pointwise negation of the extended indicator. -/
theorem negIndicatorEReal_apply (C : Set α) (x : α) :
    negIndicatorEReal C x = -(extendedIndicator C x) := rfl
