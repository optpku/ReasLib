/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Seminorm.OperatorNorm
public import ReasLib.Analysis.Seminorm.CoordinateDualNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.PNat.Defs

/-!
# Matrix operator norms and duality

Under the Riesz identification of a Euclidean space with its dual, the
primal-to-dual norm of a matrix action equals its Euclidean operator norm.
For real matrices with positive row and column counts, the operator norm
from ℓ¹ to ℓ∞ equals the maximum absolute entry. The latter formula is
obtained by maximizing the absolute row pairings on the ℓ¹ unit ball.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapters 2 and 6.
-/

public section

noncomputable section

open InnerProductSpace
open scoped BigOperators Matrix.Norms.L2Operator SeminormDualNorm SeminormOperatorNorm

namespace Matrix

variable {m n : ℕ}

/-- For a matrix `A`, composing the Euclidean realization `A.toEuclideanLin` with
`InnerProductSpace.toDual` yields the canonical dual-valued operator whose
`Seminorm.primalDualOperatorNorm` is the ordinary operator norm. -/
theorem toEuclideanLin_toDual_primalDualOperatorNorm_eq_opNorm
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(toDual ℝ (EuclideanSpace ℝ (Fin m))).toLinearMap.comp A.toEuclideanLin‖[
        normSeminorm ℝ (EuclideanSpace ℝ (Fin n)) ⇀
          normSeminorm ℝ (EuclideanSpace ℝ (Fin m)),*] =
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  simpa using Seminorm.primalDualOperatorNorm_toDual_normSeminorm_eq_opNorm A.toEuclideanLin

/-- The same Euclidean matrix specialization, after composing with `InnerProductSpace.toDual`, can
be read directly as the canonical matrix `ℓ₂`-operator norm. -/
theorem toEuclideanLin_toDual_primalDualOperatorNorm_eq_l2_opNorm
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(toDual ℝ (EuclideanSpace ℝ (Fin m))).toLinearMap.comp A.toEuclideanLin‖[
        normSeminorm ℝ (EuclideanSpace ℝ (Fin n)) ⇀
          normSeminorm ℝ (EuclideanSpace ℝ (Fin m)),*] =
      ‖A‖ := by
  simpa [Matrix.l2_opNorm_def] using toEuclideanLin_toDual_primalDualOperatorNorm_eq_opNorm A

/-- The supremum of the maximal absolute row pairing over the closed coordinate ℓ₁ unit
ball equals the largest absolute entry of the matrix. -/
theorem l1_rowPairing_sSup_eq_maxAbsEntry {m n : ℕ+}
    (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ) :
    sSup ((fun x : EuclideanSpace ℝ (Fin (n : ℕ)) ↦
      Finset.univ.sup fun j ↦ Real.nnabs (dotProduct (A j) (WithLp.ofLp x))) ''
      {x | EuclideanSpace.l1Seminorm (n : ℕ) x ≤ 1}) =
      Finset.univ.sup (fun j ↦ Finset.univ.sup fun i ↦ Real.nnabs (A j i)) := by
  let C : NNReal := Finset.univ.sup fun j ↦ Finset.univ.sup fun i ↦ Real.nnabs (A j i)
  let rowMax (x : EuclideanSpace ℝ (Fin (n : ℕ))) : NNReal :=
    Finset.univ.sup fun j ↦ Real.nnabs (dotProduct (A j) (WithLp.ofLp x))
  let ball : Set (EuclideanSpace ℝ (Fin (n : ℕ))) :=
    {x | EuclideanSpace.l1Seminorm (n : ℕ) x ≤ 1}
  change sSup (rowMax '' ball) = C
  have hupper (x : EuclideanSpace ℝ (Fin (n : ℕ))) (hx : x ∈ ball) : rowMax x ≤ C := by
    refine Finset.sup_le fun j _ ↦ ?_
    have hentry (i : Fin (n : ℕ)) : Real.nnabs (A j i) ≤ C :=
      (Finset.le_sup (f := fun i ↦ Real.nnabs (A j i)) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun j ↦ Finset.univ.sup fun i ↦ Real.nnabs (A j i))
          (Finset.mem_univ j))
    have hcoord (i : Fin (n : ℕ)) : |A j i| ≤ (C : ℝ) := by
      exact NNReal.coe_le_coe.mpr (hentry i)
    have hx' : EuclideanSpace.l1Seminorm (n : ℕ) x ≤ 1 := hx
    have hbound : |dotProduct (A j) (WithLp.ofLp x)| ≤ (C : ℝ) := by
      calc
        |dotProduct (A j) (WithLp.ofLp x)| ≤ ∑ i, |A j i * x i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (C : ℝ) * |x i| := by
          simp only [abs_mul]
          exact Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg _)
        _ = (C : ℝ) * EuclideanSpace.l1Seminorm (n : ℕ) x := by
          simp only [EuclideanSpace.l1Seminorm_apply, Finset.mul_sum, Real.norm_eq_abs]
        _ ≤ (C : ℝ) * 1 := mul_le_mul_of_nonneg_left hx' C.coe_nonneg
        _ = (C : ℝ) := mul_one _
    exact NNReal.coe_le_coe.mp hbound
  have hball : ball.Nonempty := ⟨0, by simp [ball]⟩
  have hbdd : BddAbove (rowMax '' ball) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hupper x hx
  refine le_antisymm (csSup_le (hball.image rowMax) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hupper x hx
  · refine Finset.sup_le fun j _ ↦ Finset.sup_le fun i _ ↦ ?_
    let x : EuclideanSpace ℝ (Fin (n : ℕ)) := PiLp.single 2 i 1
    have hx : x ∈ ball := by
      change EuclideanSpace.l1Seminorm (n : ℕ) x ≤ 1
      rw [EuclideanSpace.l1Seminorm_apply]
      change (∑ k, ‖WithLp.ofLp x k‖) ≤ 1
      dsimp only [x]
      rw [PiLp.ofLp_single, Fintype.sum_eq_single i]
      · simp
      · intro k hk
        simp [Pi.single_eq_of_ne hk]
    have hpair : dotProduct (A j) (WithLp.ofLp x) = A j i := by
      dsimp only [x]
      rw [PiLp.ofLp_single, dotProduct_single, mul_one]
    calc
      Real.nnabs (A j i) = Real.nnabs (dotProduct (A j) (WithLp.ofLp x)) := by rw [hpair]
      _ ≤ rowMax x := Finset.le_sup
        (f := fun k ↦ Real.nnabs (dotProduct (A k) (WithLp.ofLp x))) (Finset.mem_univ j)
      _ ≤ sSup (rowMax '' ball) := le_csSup hbdd ⟨x, hx, rfl⟩

/-- The induced ℓ₁-to-ℓ∞ norm of a real matrix, with the Euclidean output transported
through the Riesz map, equals the largest absolute entry. -/
theorem l1ToLinfty_operatorNorm_eq_maxAbsEntry {m n : ℕ+}
    (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ) :
    ‖(toDual ℝ (EuclideanSpace ℝ (Fin (m : ℕ)))).toLinearMap.comp A.toEuclideanLin‖[
      EuclideanSpace.l1Seminorm (n : ℕ) ⇀ EuclideanSpace.l1Seminorm (m : ℕ),*] =
      (↑(Finset.univ.sup fun j ↦ Finset.univ.sup fun i ↦ Real.nnabs (A j i)) : ℝ) := by
  let e := toDual ℝ (EuclideanSpace ℝ (Fin (m : ℕ)))
  have hslice :
      (fun x : EuclideanSpace ℝ (Fin (n : ℕ)) ↦
        ‖e.symm ((e.toLinearMap.comp A.toEuclideanLin) x)‖[
          EuclideanSpace.l1Seminorm (m : ℕ),*]) =
      (fun x ↦ (↑(Finset.univ.sup fun j ↦ Real.nnabs (dotProduct (A j) (WithLp.ofLp x))) : ℝ)) := by
    funext x
    change ‖e.symm (e (A.toEuclideanLin x))‖[EuclideanSpace.l1Seminorm (m : ℕ),*] = _
    rw [e.symm_apply_apply, EuclideanSpace.l1Seminorm_dualNorm_eq_lInfNorm,
      linftyNorm_eq_sup]
    have hcoord (j : Fin (m : ℕ)) :
        (A.toEuclideanLin x) j = dotProduct (A j) (WithLp.ofLp x) := by
      calc
        (A.toEuclideanLin x) j = (A *ᵥ WithLp.ofLp x) j :=
          congrArg (fun v : EuclideanSpace ℝ (Fin (m : ℕ)) ↦ v j)
            (Matrix.toLpLin_apply 2 2 A x)
        _ = dotProduct (A j) (WithLp.ofLp x) := Matrix.mulVec_apply A _ j
    have hnn (j : Fin (m : ℕ)) :
        ‖(A.toEuclideanLin x) j‖₊ = Real.nnabs (dotProduct (A j) (WithLp.ofLp x)) := by
      apply NNReal.eq
      change ‖(A.toEuclideanLin x) j‖ = |dotProduct (A j) (WithLp.ofLp x)|
      rw [hcoord, Real.norm_eq_abs]
    simp only [hnn]
  rw [Seminorm.primalDualOperatorNorm_def]
  change sSup ((fun x ↦ ‖e.symm ((e.toLinearMap.comp A.toEuclideanLin) x)‖[
    EuclideanSpace.l1Seminorm (m : ℕ),*]) '' {x | EuclideanSpace.l1Seminorm (n : ℕ) x ≤ 1}) = _
  rw [hslice]
  rw [← Set.image_image, ← NNReal.coe_sSup]
  exact congrArg ((↑) : NNReal → ℝ) (l1_rowPairing_sSup_eq_maxAbsEntry (m := m) (n := n) A)

end Matrix

end
