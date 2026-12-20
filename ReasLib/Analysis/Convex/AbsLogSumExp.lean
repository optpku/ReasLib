/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.LogSumExp
public import ReasLib.Analysis.Convex.StrongDistance
import ReasLib.Analysis.Convex.GeometricMean
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-sum-exp of absolute coordinates

`logSumExpAbs` takes the logarithm of the sum of the exponentials of the
absolute coordinates of a Euclidean vector. It bounds each absolute
coordinate from above and is convex on the entire space.

`centeredLogSumExpAbs` subtracts the value at the origin. In positive
dimension, this centered function bounds the mean absolute coordinate
from below.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ReasLib.Analysis.Convex

variable {m : ℕ}

/-- The log-sum-exp approximation of the maximum of the absolute coordinates of a real
Euclidean vector. -/
def logSumExpAbs (c : EuclideanSpace ℝ (Fin m)) : ℝ :=
  _root_.logSumExp (WithLp.toLp 2 (fun i : Fin m ↦ |c i|))

/-- Evaluating `logSumExpAbs c` unfolds to `log (∑ i, exp |c i|)`. -/
@[simp] theorem logSumExpAbs_eq (c : EuclideanSpace ℝ (Fin m)) :
    logSumExpAbs c = Real.log (∑ i : Fin m, Real.exp |c i|) :=
  rfl

/-- The absolute-coordinate log-sum-exp sends the zero vector to `log m`. -/
@[simp] theorem logSumExpAbs_zero :
    logSumExpAbs (0 : EuclideanSpace ℝ (Fin m)) = Real.log (m : ℝ) := by
  simp [logSumExpAbs_eq]

/-- The absolute value of each coordinate of `c` is at most its absolute-coordinate log-sum-exp. -/
theorem abs_apply_le_logSumExpAbs (c : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |c i| ≤ logSumExpAbs c := by
  have hsingle :
      Real.exp |c i| ≤ ∑ j : Fin m, Real.exp |c j| := by
    exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos |c j|).le) (Finset.mem_univ i)
  rw [logSumExpAbs_eq, Real.le_log_iff_exp_le]
  · simpa using hsingle
  · exact lt_of_lt_of_le (Real.exp_pos |c i|) hsingle

/-- The absolute-coordinate log-sum-exp centered by its value `log m` at the zero vector. -/
def centeredLogSumExpAbs (c : EuclideanSpace ℝ (Fin m)) : ℝ :=
  logSumExpAbs c - Real.log (m : ℝ)

/-- Evaluating `centeredLogSumExpAbs c` unfolds to the centered log-sum-exp formula. -/
@[simp] theorem centeredLogSumExpAbs_eq (c : EuclideanSpace ℝ (Fin m)) :
    centeredLogSumExpAbs c = logSumExpAbs c - Real.log (m : ℝ) :=
  rfl

/-- The centered log-sum-exp kernel vanishes at the zero vector. -/
@[simp] theorem centeredLogSumExpAbs_zero :
    centeredLogSumExpAbs (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  rw [centeredLogSumExpAbs_eq, logSumExpAbs_zero, sub_self]

/-- For nonnegative `a` and `b`, the exponential of the absolute coordinate of `a • x + b • y`
is bounded by the product of the corresponding exponential coordinates raised to `a` and `b`. -/
theorem exp_abs_smul_add_apply_le_mul_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    Real.exp |(a • x + b • y) i| ≤
      (Real.exp |x i|) ^ a * (Real.exp |y i|) ^ b := by
  -- First replace the absolute value of the affine combination by the triangle inequality.
  have habs :
      |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    calc
      |(a • x + b • y) i| = |a * x i + b * y i| := by
        simp [smul_eq_mul]
      _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
  -- Then monotonicity of `exp` and the `exp (u + v) = exp u * exp v` identity finish the bridge.
  have hx :
      Real.exp (a * |x i|) = (Real.exp |x i|) ^ a := by
    rw [mul_comm, Real.exp_mul]
  have hy :
      Real.exp (b * |y i|) = (Real.exp |y i|) ^ b := by
    rw [mul_comm, Real.exp_mul]
  calc
    Real.exp |(a • x + b • y) i| ≤ Real.exp (a * |x i| + b * |y i|) := by
      exact Real.exp_le_exp.mpr habs
    _ = Real.exp (a * |x i|) * Real.exp (b * |y i|) := by
      rw [Real.exp_add]
    _ = (Real.exp |x i|) ^ a * (Real.exp |y i|) ^ b := by
      rw [hx, hy]

/-- For nonnegative `a` and `b` summing to one, the absolute-coordinate exponential sum at
`a • x + b • y` is at most the corresponding weighted geometric mean of the sums at `x` and `y`. -/
theorem sumExpAbs_smul_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, Real.exp |(a • x + b • y) i|) ≤
      (∑ i : Fin m, Real.exp |x i|) ^ a * (∑ i : Fin m, Real.exp |y i|) ^ b := by
  by_cases ha0 : a = 0
  · -- If `a = 0`, the affine combination collapses to `y`.
    have hb1 : b = 1 := by linarith
    simp [ha0, hb1]
  by_cases hb0 : b = 0
  · -- If `b = 0`, the affine combination collapses to `x`.
    have ha1 : a = 1 := by linarith
    simp [hb0, ha1]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hsum :
      (∑ i : Fin m, Real.exp |(a • x + b • y) i|) ≤
        ∑ i : Fin m, (Real.exp |x i|) ^ a * (Real.exp |y i|) ^ b := by
    -- Sum the pointwise interpolation inequality over all coordinates.
    refine Finset.sum_le_sum fun i _ ↦ exp_abs_smul_add_apply_le_mul_rpow ha hb x y i
  refine hsum.trans ?_
  exact Real.sum_rpow_mul_rpow_le Finset.univ ha' hb' hab
    (fun i : Fin m ↦ Real.exp |x i|) (fun i : Fin m ↦ Real.exp |y i|)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)

/-- For `m > 0`, the absolute-coordinate exponential sum is strictly positive. -/
theorem sumExpAbs_pos (hm : 0 < m) (c : EuclideanSpace ℝ (Fin m)) :
    0 < ∑ i : Fin m, Real.exp |c i| := by
  -- A single positive summand already forces the whole finite sum to be positive.
  let i : Fin m := ⟨0, hm⟩
  have hsingle :
      Real.exp |c i| ≤ ∑ j : Fin m, Real.exp |c j| := by
    exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos |c j|).le) (Finset.mem_univ i)
  exact lt_of_lt_of_le (Real.exp_pos |c i|) hsingle

/-- The absolute-coordinate log-sum-exp is convex on the entire Euclidean space. -/
theorem convexOn_univ_logSumExpAbs :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
      (logSumExpAbs : EuclideanSpace ℝ (Fin m) → ℝ) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    -- The empty sum is zero at every point.
    simp [logSumExpAbs_eq]
  · have ht : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    have hconv := convexOn_log_sum_exp_of_convexOn
      (Set.univ : Set (EuclideanSpace ℝ (Fin m))) ht
      (f := fun i x ↦ |x i|) (fun i _ ↦ by
        refine ⟨convex_univ, ?_⟩
        intro x _ y _ a b ha hb _
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x i) (b * y i))
    have hfun : (logSumExpAbs : EuclideanSpace ℝ (Fin m) → ℝ) =
        (fun x ↦ Real.log (∑ i : Fin m, Real.exp |x i|)) :=
      funext logSumExpAbs_eq
    rw [hfun]
    exact hconv

/-- In positive dimension `m`, the centered log-sum-exp dominates the coordinate `ℓ₁` norm
scaled by `(m : ℝ)⁻¹`. -/
theorem inv_card_mul_l1Norm_le_centeredLogSumExpAbs {c : EuclideanSpace ℝ (Fin m)} (hm : 0 < m) :
    ((m : ℝ)⁻¹) * EuclideanSpace.l1Norm c ≤ centeredLogSumExpAbs c := by
  have hm0 : (m : ℝ) ≠ 0 := by
    exact_mod_cast hm.ne'
  have hweights : ∑ i : Fin m, (m : ℝ)⁻¹ = 1 := by
    simp [hm0]
  have hconcave :=
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := Finset.univ)
      (w := fun _ : Fin m ↦ (m : ℝ)⁻¹)
      (p := fun i : Fin m ↦ Real.exp |c i|)
      (h₀ := fun _ _ ↦ by positivity)
      (h₁ := hweights)
      (hmem := fun i _ ↦ Real.exp_pos |c i|)
  -- Jensen for `log` on the equally weighted exponential coordinates yields the lower bound.
  calc
    ((m : ℝ)⁻¹) * EuclideanSpace.l1Norm c
        = ∑ i : Fin m, (m : ℝ)⁻¹ * Real.log (Real.exp |c i|) := by
            rw [EuclideanSpace.l1Norm_eq_sum_abs]
            simp only [Real.log_exp, Finset.mul_sum]
    _ ≤ Real.log (∑ i : Fin m, (m : ℝ)⁻¹ * Real.exp |c i|) := by
          simpa only [smul_eq_mul] using hconcave
    _ = Real.log ((m : ℝ)⁻¹ * ∑ i : Fin m, Real.exp |c i|) := by
          rw [Finset.mul_sum]
    _ = centeredLogSumExpAbs c := by
          rw [centeredLogSumExpAbs_eq, logSumExpAbs_eq]
          rw [Real.log_mul (inv_ne_zero hm0) (sumExpAbs_pos hm c).ne', Real.log_inv]
          ring

/-- The centered absolute-coordinate log-sum-exp is convex, vanishes at zero, and uniformly
dominates a positive multiple of the coordinate `ℓ₁` norm. -/
instance instIsStrongDistanceFunctionCenteredLogSumExpAbs :
    IsStrongDistanceFunction (centeredLogSumExpAbs : EuclideanSpace ℝ (Fin m) → ℝ) where
  convexOn_univ := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    -- Subtracting the same constant from both sides preserves the convexity inequality.
    have hmain :
        logSumExpAbs (a • x + b • y) ≤ a • logSumExpAbs x + b • logSumExpAbs y := by
      exact convexOn_univ_logSumExpAbs.2 (x := x) (by simp) (y := y) (by simp) ha hb hab
    let L : ℝ := Real.log (m : ℝ)
    have hconst : a * L + b * L = L := by
      calc
        a * L + b * L = (a + b) * L := by ring
        _ = L := by rw [hab, one_mul]
    calc
      centeredLogSumExpAbs (a • x + b • y) = logSumExpAbs (a • x + b • y) - L := by
        rfl
      _ ≤ (a • logSumExpAbs x + b • logSumExpAbs y) - L := by
        exact sub_le_sub_right hmain L
      _ = a * logSumExpAbs x + b * logSumExpAbs y - L := by
        rfl
      _ = a * logSumExpAbs x + b * logSumExpAbs y - (a * L + b * L) := by
        rw [hconst]
      _ = a * (logSumExpAbs x - L) + b * (logSumExpAbs y - L) := by
        ring
      _ = a • centeredLogSumExpAbs x + b • centeredLogSumExpAbs y := by
        simp only [centeredLogSumExpAbs_eq, L, smul_eq_mul]
  map_zero := centeredLogSumExpAbs_zero
  exists_pos_le_mul_l1Norm := by
    by_cases hm : m = 0
    · subst hm
      -- In dimension zero every point is `0`, so any positive witness works.
      refine ⟨1, zero_lt_one, ?_⟩
      intro c
      have hc : c = 0 := by
        ext i
        exact Fin.elim0 i
      rw [hc]
      rw [EuclideanSpace.l1Norm_eq_sum_abs]
      simp
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      -- For `m > 0`, Jensen provides the uniform witness `δ = (m : ℝ)⁻¹`.
      refine ⟨(m : ℝ)⁻¹, by positivity, ?_⟩
      intro c
      exact inv_card_mul_l1Norm_le_centeredLogSumExpAbs hmpos

end ReasLib.Analysis.Convex
