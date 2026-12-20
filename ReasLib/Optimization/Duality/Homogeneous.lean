/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.Subgradient
public import ReasLib.LinearAlgebra.Matrix.Dual.Adjoint

/-!
# Support-function optimality conditions for homogeneous programs

For nonempty closed convex coordinate sets `C` and `D` and a linear map `A`, the
paired support-function subgradient conditions at `A.coordinateAdjoint u` and `-u`
are equivalent to two extrema. The point `x` maximizes the pairing with
`A.coordinateAdjoint u` over `C`, and `A x` minimizes the pairing with `u` over `D`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 31.
-/

public section

namespace SupportFunction

/-- For nonempty closed convex coordinate sets `C` and `D`, the paired support subgradient
conditions at `A.coordinateAdjoint u` and `-u` are equivalent to `x` maximizing the adjoint
pairing on `C` and `A x` minimizing the pairing with `u` on `D`. -/
theorem homogeneous_subgradient_iff_support_extrema {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (C : Set (Fin n → ℝ)) (D : Set (Fin m → ℝ))
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hDne : D.Nonempty) (hDclosed : IsClosed D) (hDconv : Convex ℝ D)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (IsEuclideanSubgradientAt (coordinate C) (A.coordinateAdjoint u) x ∧
      IsEuclideanSubgradientAt (coordinate D) (-u) (A x)) ↔
      (x ∈ C ∧ ∀ z ∈ C, dotProduct z (A.coordinateAdjoint u) ≤
        dotProduct x (A.coordinateAdjoint u)) ∧
      (A x ∈ D ∧ ∀ z ∈ D, dotProduct (A x) u ≤ dotProduct z u) := by
  rw [coordinate_subgradient_iff_isMax C hCne hCclosed hCconv,
    coordinate_subgradient_iff_isMax D hDne hDclosed hDconv]
  simp only [dotProduct_neg]
  constructor
  · rintro ⟨hC, hDmem, hDmax⟩
    exact ⟨hC, hDmem, fun z hz => neg_le_neg_iff.mp (hDmax z hz)⟩
  · rintro ⟨hC, hDmem, hDmin⟩
    exact ⟨hC, hDmem, fun z hz => neg_le_neg_iff.mpr (hDmin z hz)⟩

end SupportFunction
