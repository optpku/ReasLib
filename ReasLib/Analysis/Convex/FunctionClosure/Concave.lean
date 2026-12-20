/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure

/-!
# Concave functions and their closure

An extended-real function on a finite real coordinate space is concave if its
negative is convex, and closed concave if its negative is closed convex.
Its concave closure is obtained by taking the convex closure of its negative
and negating the result.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 30.
-/

@[expose] public section

/-- The concave closure is the negative of the convex closure of the negated function. -/
noncomputable def concaveClosure {n : ℕ} (g : (Fin n → ℝ) → EReal) :
    (Fin n → ℝ) → EReal :=
  fun x ↦ -(convexFunctionClosure (fun z ↦ -g z) x)

/-- An extended-real-valued function on `ℝ^n` is concave when its negative is convex. -/
def ConcaveFunction {n : ℕ} (g : (Fin n → ℝ) → EReal) : Prop :=
  ConvexFunction (fun x ↦ - g x)

/-- An extended-real-valued function on `ℝ^n` is closed and concave when its negative is a
closed convex function. -/
def ClosedConcaveFunction {n : ℕ} (g : (Fin n → ℝ) → EReal) : Prop :=
  ERealFunction.ClosedConvexFunction (fun x ↦ - g x)
