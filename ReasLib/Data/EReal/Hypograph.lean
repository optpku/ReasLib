/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.Function

/-!
# Hypographs of extended-real functions

The real-height hypograph of an extended-real function consists of the pairs
`(x, t)` with real height `t` at most the function value at `x`. Its projection
onto the domain is the effective domain used for concave functions, namely the
points where the value is strictly above negative infinity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 30.
-/

@[expose] public section

/-- The real-height hypograph consists of points whose real height is at most the function value. -/
def ERealFunction.realHypograph {α : Type*} (g : α → EReal) : Set (α × ℝ) :=
  {p | (p.2 : EReal) ≤ g p.1}

/-- A pair lies in the real-height hypograph when its height is at most the function value. -/
@[simp] theorem ERealFunction.mem_realHypograph {α : Type*} {g : α → EReal} {p : α × ℝ} :
    p ∈ realHypograph g ↔ (p.2 : EReal) ≤ g p.1 :=
  Iff.rfl

/-- The effective domain of a concave extended-real function consists of points where its
value is strictly greater than negative infinity. -/
def extendedRealEffectiveDomain {α : Type*} (g : α → EReal) : Set α :=
  {x | (⊥ : EReal) < g x}
