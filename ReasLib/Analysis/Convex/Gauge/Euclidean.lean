/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.PolarSupport
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import ReasLib.LinearAlgebra.Matrix.DotProduct

/-!
# The Euclidean norm as a self-polar gauge

The Euclidean norm on a finite real coordinate space, viewed as an extended-real
function, is both the gauge and the support function of the Euclidean unit ball.
These two descriptions show that its polar gauge is the Euclidean norm itself.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

/-- The Euclidean norm of a real coordinate vector, coerced to `EReal`,
is the square root of its self-dot product. -/
@[expose] noncomputable def euclideanNormEReal {n : ℕ} (x : Fin n → ℝ) : EReal :=
  ((Real.sqrt (dotProduct x x) : ℝ) : EReal)

/-- The extended-real Euclidean norm is the coerced real gauge of its unit ball. -/
theorem euclideanNormEReal_eq_gauge_unitBall {n : ℕ} :
    euclideanNormEReal (n := n) = fun x => (gauge (piEuclideanUnitBall n) x : EReal) := by
  funext x
  apply (EReal.coe_eq_coe_iff).2
  let B : Set (Fin n → ℝ) := piEuclideanUnitBall n
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ y ∈ B, x = r • y}
  have hS_nonempty : S.Nonempty := by
    rcases exists_unitBall_smul_eq (n := n) x with ⟨y, hyB, hxy⟩
    refine ⟨Real.sqrt (dotProduct x x), ?_⟩
    refine ⟨Real.sqrt_nonneg _, y, by simpa [B] using hyB, hxy⟩
  have hBdd : BddBelow S := by
    refine ⟨0, ?_⟩
    intro r hr
    exact hr.1
  have hle : Real.sqrt (dotProduct x x) ≤ sInf S := by
    refine le_csInf hS_nonempty ?_
    intro r hr
    rcases hr with ⟨hr0, y, hyB, hxy⟩
    have hy_sqrt : Real.sqrt (dotProduct y y) ≤ (1 : ℝ) := by
      simpa [B, piEuclideanUnitBall] using hyB
    have hyy_le : dotProduct y y ≤ (1 : ℝ) := by
      have h := (Real.sqrt_le_iff).1 hy_sqrt
      simpa using h.2
    have hdot : dotProduct x x = r * r * dotProduct y y := by
      calc
        dotProduct x x = dotProduct (r • y) (r • y) := by simp [hxy]
        _ = r * r * dotProduct y y := by
              simp [dotProduct_smul, smul_eq_mul, mul_comm, mul_left_comm]
    have hdot_le : dotProduct x x ≤ r ^ 2 := by
      have hmul :
          r * r * dotProduct y y ≤ r * r * (1 : ℝ) :=
        mul_le_mul_of_nonneg_left hyy_le (mul_nonneg hr0 hr0)
      have hmul' : r * r * dotProduct y y ≤ r * r := by
        simpa [mul_assoc] using hmul
      simpa [hdot, pow_two] using hmul'
    exact (Real.sqrt_le_iff).2 ⟨hr0, hdot_le⟩
  have hge : sInf S ≤ Real.sqrt (dotProduct x x) := by
    have hmem : Real.sqrt (dotProduct x x) ∈ S := by
      rcases exists_unitBall_smul_eq (n := n) x with ⟨y, hyB, hxy⟩
      refine ⟨Real.sqrt_nonneg _, y, by simpa [B] using hyB, hxy⟩
    exact csInf_le hBdd hmem
  have hEq : Real.sqrt (dotProduct x x) = sInf S := le_antisymm hle hge
  rw [gauge_eq_sInf_nonneg]
  exact hEq

/-- The extended-real Euclidean norm is the coordinate support of its unit ball. -/
theorem euclideanNormEReal_eq_support_unitBall {n : ℕ} :
    euclideanNormEReal (n := n) = SupportFunction.coordinate (piEuclideanUnitBall n) := by
  funext x
  unfold euclideanNormEReal
  apply le_antisymm
  · obtain ⟨y, hy, hyx⟩ := EuclideanSpace.exists_dotProduct_eq_sqrt_on_unitBall x
    rw [← hyx, dotProduct_comm]
    exact SupportFunction.coe_dotProduct_le_coordinate (x := y) (p := x) hy
  · refine (SupportFunction.coordinate_le_coe_iff _ _ _).2 fun y hy => ?_
    rw [dotProduct_comm]
    exact EuclideanSpace.dotProduct_le_sqrt_of_mem_unitBall x y hy

/-- The extended-real Euclidean norm is equal to its polar gauge. -/
theorem polarGauge_euclideanNormEReal {n : ℕ} :
    polarGauge (euclideanNormEReal (n := n)) = euclideanNormEReal (n := n) := by
  funext xStar
  apply le_antisymm
  · have hCne : (piEuclideanUnitBall n).Nonempty := by
      refine ⟨0, ?_⟩
      simp [piEuclideanUnitBall]
    have hCabs :
        ∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ piEuclideanUnitBall n, x = r • y :=
      piEuclideanUnitBall_absorbing (n := n)
    have hle :
        polarGauge (fun x => (gauge (piEuclideanUnitBall n) x : EReal)) xStar ≤
          SupportFunction.coordinate (piEuclideanUnitBall n) xStar :=
      polarGauge_gauge_le_coordinateSupport (C := piEuclideanUnitBall n) hCne hCabs
        xStar
    have hle' :
        polarGauge (euclideanNormEReal (n := n)) xStar ≤
          SupportFunction.coordinate (piEuclideanUnitBall n) xStar := by
      simpa [euclideanNormEReal_eq_gauge_unitBall] using hle
    simpa [euclideanNormEReal_eq_support_unitBall] using hle'
  · have hle :
        SupportFunction.coordinate (piEuclideanUnitBall n) xStar ≤
          polarGauge (fun x => (gauge (piEuclideanUnitBall n) x : EReal)) xStar :=
      SupportFunction.coordinate_le_polarGauge_gauge (C := piEuclideanUnitBall n) xStar
    have hle' :
        SupportFunction.coordinate (piEuclideanUnitBall n) xStar ≤
          polarGauge (euclideanNormEReal (n := n)) xStar := by
      simpa [euclideanNormEReal_eq_gauge_unitBall] using hle
    simpa [euclideanNormEReal_eq_support_unitBall] using hle'
