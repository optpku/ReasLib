module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import ReasLib.Analysis.Series.Dissipation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

/-!
# Energy estimates for the reduced ADMM orbit

The reduced energy is a weighted sum of the coordinate squares of the
second image and the multiplier variable. Its one-step change splits
into graph pairings, increment squares, and a mixed dot product. Weighted
Young inequalities bound the mixed term.

For a positive step parameter and a nonnegative sum of graph pairings,
summability of the squared residuals implies summability of the squared
second-image increments. A separate one-step estimate uses monotonicity
between consecutive second-block graph points to control the energy
augmented by a preceding residual term.
-/

@[expose] public section

namespace ADMM.ConvergenceProof

/-- The coordinate square of a real vector is the sum of its coordinate squares,
independent of the supremum norm on `Fin m → ℝ`. -/
def coordinateSquare {m : ℕ} (x : Fin m → ℝ) : ℝ := dotProduct x x

/-- The sum of squares of the coordinates of a real vector is nonnegative. -/
lemma coordinateSquare_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ coordinateSquare x := by
  unfold coordinateSquare dotProduct
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

/-- For any real step parameter and arbitrary reduced ADMM endpoints, the change in
weighted energy equals the signed combination of the two graph pairings, the
increment squares, and their mixed pairing. -/
theorem reduced_energy_identity {m : ℕ} (γ : ℝ)
    (η₀ η₁ w₀ w₁ : Fin m → ℝ) :
    (γ ^ 2 * coordinateSquare w₁ + γ * coordinateSquare η₁) -
      (γ ^ 2 * coordinateSquare w₀ + γ * coordinateSquare η₀) =
    -2 * γ *
      (dotProduct (η₀ - γ • w₀ - (η₁ + (w₁ - w₀))) (η₁ + (w₁ - w₀)) +
        dotProduct (γ • w₀ + (w₁ - w₀)) η₁) -
      γ * coordinateSquare (η₁ - η₀) -
      2 * γ * dotProduct (η₁ - η₀) (w₁ - w₀) -
      γ * (2 - γ) * coordinateSquare (w₁ - w₀) := by
  simp only [coordinateSquare, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm η₀ η₁, dotProduct_comm η₀ w₁, dotProduct_comm η₀ w₀,
    dotProduct_comm η₁ w₁, dotProduct_comm η₁ w₀, dotProduct_comm w₀ w₁]
  ring

/-- Weighted Young inequality for real coordinate vectors: the negative doubled dot
product is bounded by half the first coordinate square plus twice the second. -/
theorem coordinate_young_bound {m : ℕ} (d r : Fin m → ℝ) :
    -2 * dotProduct d r ≤ coordinateSquare d / 2 + 2 * coordinateSquare r := by
  have h := coordinateSquare_nonneg (d + (2 : ℝ) • r)
  simp only [coordinateSquare, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul] at h
  rw [dotProduct_comm r d] at h
  dsimp only [coordinateSquare]
  nlinarith

/-- For a nonnegative step parameter, the new reduced energy plus the weighted
second-image increment square and the two signed graph pairings is bounded by
the previous energy plus the weighted residual square. -/
theorem reduced_energy_descent {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (η₀ η₁ w₀ w₁ : Fin m → ℝ) :
    (γ ^ 2 * coordinateSquare w₁ + γ * coordinateSquare η₁) +
      (γ / 2) * coordinateSquare (η₁ - η₀) +
      2 * γ *
        (dotProduct (η₀ - γ • w₀ - (η₁ + (w₁ - w₀))) (η₁ + (w₁ - w₀)) +
          dotProduct (γ • w₀ + (w₁ - w₀)) η₁) ≤
    (γ ^ 2 * coordinateSquare w₀ + γ * coordinateSquare η₀) +
      γ ^ 2 * coordinateSquare (w₁ - w₀) := by
  have hid := reduced_energy_identity γ η₀ η₁ w₀ w₁
  have hyoung := mul_le_mul_of_nonneg_left (coordinate_young_bound (η₁ - η₀)
    (w₁ - w₀)) hγ
  nlinarith

/-- For a positive step parameter and a nonnegative sum of graph pairings at every
step, summable residual squares imply summable second-image increment squares. -/
theorem reduced_increment_summable {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (η w : ℕ → Fin m → ℝ)
    (hpair : ∀ k, 0 ≤
      dotProduct (η k - γ • w k - (η (k + 1) + (w (k + 1) - w k)))
        (η (k + 1) + (w (k + 1) - w k)) +
      dotProduct (γ • w k + (w (k + 1) - w k)) (η (k + 1)))
    (hres : Summable (fun k ↦ coordinateSquare (w (k + 1) - w k))) :
    Summable (fun k ↦ coordinateSquare (η (k + 1) - η k)) := by
  let L : ℕ → ℝ := fun k ↦ γ ^ 2 * coordinateSquare (w k) +
    γ * coordinateSquare (η k)
  have hL : ∀ k, 0 ≤ L k := by
    intro k
    exact add_nonneg (mul_nonneg (sq_nonneg _) (coordinateSquare_nonneg _))
      (mul_nonneg hγ.le (coordinateSquare_nonneg _))
  have hstep : ∀ k, L (k + 1) + (γ / 2) * coordinateSquare (η (k + 1) - η k) ≤
      L k + γ ^ 2 * coordinateSquare (w (k + 1) - w k) := by
    intro k
    have h := reduced_energy_descent hγ.le (η k) (η (k + 1)) (w k) (w (k + 1))
    have hnonneg := mul_nonneg (show 0 ≤ 2 * γ by positivity) (hpair k)
    dsimp only [L]
    linarith
  have hs := energy_forced_dissipation_summable hL
    (fun k ↦ mul_nonneg (by positivity) (coordinateSquare_nonneg _))
    (fun k ↦ mul_nonneg (sq_nonneg _) (coordinateSquare_nonneg _))
    (hres.mul_left (γ ^ 2)) hstep
  have hhalf : γ / 2 ≠ 0 := by positivity
  simpa only [← mul_assoc, inv_mul_cancel₀ hhalf, one_mul] using hs.mul_left (γ / 2)⁻¹

end ADMM.ConvergenceProof

namespace ADMM.UnitCircle.Supply

open ADMM.ConvergenceProof (coordinateSquare coordinateSquare_nonneg)

/-- Young's inequality controls coordinate pairings without depending on the
supremum norm instance of the coordinate function type. -/
theorem abs_dotProduct_le_square {m : ℕ} (x y : Fin m → ℝ) :
    |dotProduct x y| ≤ (coordinateSquare x + coordinateSquare y) / 2 := by
  have hp := coordinateSquare_nonneg (x + y)
  have hm := coordinateSquare_nonneg (x - y)
  simp only [coordinateSquare, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub] at hp hm
  rw [dotProduct_comm y x] at hp hm
  apply abs_le.mpr
  constructor <;> dsimp only [coordinateSquare] <;> linarith

end ADMM.UnitCircle.Supply

namespace ADMM.ConvergenceProof

/-- A symmetric Young bound with an arbitrary real coefficient, in the
coordinate inner product used by the normalized ADMM orbit. -/
lemma coordinate_young_abs {m : ℕ} (a : ℝ) (d r : Fin m → ℝ) :
    2 * a * dotProduct d r ≤ |a| * (coordinateSquare d + coordinateSquare r) := by
  have hsign : a * dotProduct d r ≤ |a| * |dotProduct d r| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hscale := mul_le_mul_of_nonneg_left
    (ADMM.UnitCircle.Supply.abs_dotProduct_le_square d r)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg a))
  calc
    2 * a * dotProduct d r = 2 * (a * dotProduct d r) := by ring
    _ ≤ 2 * (|a| * |dotProduct d r|) := mul_le_mul_of_nonneg_left hsign (by norm_num)
    _ = (2 * |a|) * |dotProduct d r| := by ring
    _ ≤ (2 * |a|) * ((coordinateSquare d + coordinateSquare r) / 2) := hscale
    _ = |a| * (coordinateSquare d + coordinateSquare r) := by ring

/-- Classical one-step descent, using monotonicity between two consecutive
second-block graph points. For a nonnegative relaxation parameter and
a nonnegative sum of block pairings, the primal-dual energy is augmented by
the weighted residual square from the preceding step. -/
lemma classical_energy_step {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (η₀ η₁ w₀ w₁ rprev : Fin m → ℝ)
    (hpair : 0 ≤
      dotProduct (η₀ - γ • w₀ - (η₁ + (w₁ - w₀))) (η₁ + (w₁ - w₀)) +
        dotProduct (γ • w₀ + (w₁ - w₀)) η₁)
    (hadj : 0 ≤ dotProduct (η₁ - η₀) ((w₁ - w₀) + (γ - 1) • rprev)) :
    (γ ^ 2 * coordinateSquare w₁ + γ * coordinateSquare η₁ +
        γ * |γ - 1| * coordinateSquare (w₁ - w₀)) +
      γ * (1 - |γ - 1|) * coordinateSquare (η₁ - η₀) +
      γ * (2 - γ - |γ - 1|) * coordinateSquare (w₁ - w₀) ≤
    γ ^ 2 * coordinateSquare w₀ + γ * coordinateSquare η₀ +
      γ * |γ - 1| * coordinateSquare rprev := by
  have heq := reduced_energy_identity γ η₀ η₁ w₀ w₁
  have hy := coordinate_young_abs (γ - 1) (η₁ - η₀) rprev
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hadj
  nlinarith [mul_nonneg hγ hpair, mul_nonneg hγ hadj,
    mul_le_mul_of_nonneg_left hy hγ]

end ADMM.ConvergenceProof
