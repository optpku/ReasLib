/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Polyhedral convex cones

`ConvexCone.IsPolyhedral` expresses that a real convex cone is the intersection
of finitely many homogeneous linear half-spaces. Each half-space requires one
linear functional to take a nonnegative value.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 39.
-/

@[expose] public section

/-- A convex cone is polyhedral if it can be described by finitely many linear inequalities
(an `H`-representation): there are finitely many linear functionals `φ i` such that
`x ∈ C` iff `0 ≤ φ i x` for all `i`. -/
def ConvexCone.IsPolyhedral {V : Type*} [AddCommGroup V] [Module ℝ V] (C : ConvexCone ℝ V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (φ : ι → V →ₗ[ℝ] ℝ),
    (C : Set V) = { x | ∀ i, 0 ≤ φ i x }
