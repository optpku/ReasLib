/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.AffineSpace.Matrix
public import ReasLib.Analysis.Convex.Polyhedral.CoordinateHalfspaces

/-!
# Polyhedrality of affine subspaces

Every affine set in a finite-dimensional real coordinate space is polyhedral.
A matrix equation describes the affine set, and each row equation splits into
two opposite closed halfspace inequalities. In particular, the affine span of
any set is polyhedral.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 20.
-/

public section

open scoped Matrix

/-- Affine subsets of `ℝ^n` are polyhedral convex sets. -/
theorem IsAffineSet.isPolyhedral
    {n : ℕ} {M : Set (Fin n → ℝ)}
    (hMaff : IsAffineSet n M) :
    IsPolyhedralConvexSet n M := by
  rcases (affineSet_iff_eq_mulVec (m := 0) (n := n) (b := (0 : Fin 0 → ℝ)) (B := 0)).2
      M hMaff with
    ⟨m, b, B, hMrepr⟩
  have hFiberEq :
      {x : Fin n → ℝ | B.mulVec x = b} =
        {x : Fin n → ℝ | ∀ i : Fin m, x ⬝ᵥ B i = b i} := by
    ext x
    constructor
    · intro hx i
      have hxi := congrArg (fun f : Fin m → ℝ => f i) hx
      simpa [Matrix.mulVec, dotProduct_comm] using hxi
    · intro hx
      ext i
      simpa [Matrix.mulVec, dotProduct_comm] using hx i
  have hFiberPoly :
      IsPolyhedralConvexSet n {x : Fin n → ℝ | B.mulVec x = b} := by
    have hEqPoly :
        IsPolyhedralConvexSet n {x : Fin n → ℝ | ∀ i : Fin m, x ⬝ᵥ B i = b i} := by
      simpa using
        (polyhedralConvexSet_solutionSet_linearEq_and_inequalities
          n m 0 (fun i : Fin m => B i) b
          (fun j : Fin 0 => (0 : Fin n → ℝ)) (fun j : Fin 0 => (0 : ℝ)))
    simpa [hFiberEq] using hEqPoly
  simpa [hMrepr] using hFiberPoly

/-- The affine span of any subset of `ℝ^n` is polyhedral convex. -/
theorem isPolyhedralConvexSet_affineSpan
    {n : ℕ} (C : Set (Fin n → ℝ)) :
    IsPolyhedralConvexSet n (affineSpan ℝ C : Set (Fin n → ℝ)) := by
  exact
    IsAffineSet.isPolyhedral
      (n := n)
      ((isAffineSet_iff_affineSubspace n (affineSpan ℝ C : Set (Fin n → ℝ))).2
        ⟨affineSpan ℝ C, rfl⟩)
