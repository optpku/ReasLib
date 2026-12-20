/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Attaining a finite infimum from approximate bounds

Suppose an extended-real-valued function has a finite infimum `m`. A
point whose value is at most `m + 1 / (k + 1)` for every natural number
`k` attains `m`, by convergence of the tolerances to zero. Applied to a
function restricted to a set, this turns membership in all the shrinking
approximate sublevel sets into a constrained minimum.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 27,
  for the constrained attainment application.
-/

@[expose] public section

open Filter Topology

namespace EReal

/-- Membership in every shrinking approximate sublevel at a finite restricted infimum
characterizes a minimizer. -/
theorem eq_iInf_of_le_approx {α : Type*} {f : α → EReal} (x : α)
    (ht : (⨅ y, f y) ≠ ⊤) (hb : (⨅ y, f y) ≠ ⊥)
    (h : ∀ k : ℕ, f x ≤ ((((⨅ y, f y).toReal + 1 / (k + 1 : ℝ)) : ℝ) : EReal)) :
    f x = ⨅ y, f y := by
  apply le_antisymm _ (iInf_le f x)
  rw [← EReal.coe_toReal ht hb]
  apply ge_of_tendsto' (x := atTop) (f := fun k : ℕ => (((⨅ y, f y).toReal + 1 / (k + 1 : ℝ) : ℝ) : EReal)) _ h
  apply EReal.tendsto_coe.mpr
  simpa using (tendsto_const_nhds (x := (⨅ y, f y).toReal)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end EReal
