/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Prod

/-!
# Subdifferentials of real-valued saddle functions

For a real-valued kernel on a product of finite-dimensional coordinate spaces,
the first partial subdifferential consists of slopes of affine upper bounds on
the first slice. The second consists of slopes of affine lower bounds on the
second slice. `realSaddleSubdifferentialOn` pairs these slopes by taking the
Cartesian product of the two sets. The module also defines their pairing
with a direction and the closed Euclidean ball in split coordinates.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 35.
-/

@[expose] public section

/-- The concave subdifferential of a real-valued saddle kernel in the first variable on `C`
at `(u, v)`. -/
def realPartialSubdifferentialInFirstVariableOn {m n : ℕ}
    (C : Set (Fin m → ℝ)) (K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Set (Fin m → ℝ) :=
  {uStar | ∀ u' ∈ C, K u' v ≤ K u v + ∑ i : Fin m, uStar i * (u' i - u i)}

/-- The convex subdifferential of a real-valued saddle kernel in the second variable on `D`
at `(u, v)`. -/
def realPartialSubdifferentialInSecondVariableOn {m n : ℕ}
    (D : Set (Fin n → ℝ)) (K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {vStar | ∀ v' ∈ D, K u v' ≥ K u v + ∑ i : Fin n, vStar i * (v' i - v i)}

/-- The bilinear pairing of a product subgradient `(u*, v*)` with a direction `(u', v')`. -/
def saddleSubgradientPairing {m n : ℕ}
    (uStar : Fin m → ℝ) (uDir : Fin m → ℝ)
    (vStar : Fin n → ℝ) (vDir : Fin n → ℝ) : ℝ :=
  (∑ i : Fin m, uStar i * uDir i) + ∑ j : Fin n, vStar j * vDir j

/-- The saddle subdifferential of a real-valued saddle kernel on `C × D` at `(u, v)`, written as
the product of the concave and convex partial subdifferentials. -/
def realSaddleSubdifferentialOn {m n : ℕ}
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ))
    (K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  realPartialSubdifferentialInFirstVariableOn C K u v ×ˢ
    realPartialSubdifferentialInSecondVariableOn D K u v

/-- The closed Euclidean ball of radius `ε` in `ℝ^m × ℝ^n`, written in split coordinates. -/
def splitEuclideanClosedBall {m n : ℕ} (ε : ℝ) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p |
    (∑ i : Fin m, p.1 i ^ (2 : ℕ)) + ∑ j : Fin n, p.2 j ^ (2 : ℕ) ≤ ε ^ (2 : ℕ)}
