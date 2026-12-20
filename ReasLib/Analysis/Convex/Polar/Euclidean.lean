/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polar
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates
import Mathlib.Tactic.NormNum

/-!
# Unit polars of Euclidean balls and a simplex

The unit polar of the simplex of nonnegative vectors with coordinate sum
at most one consists of functionals whose value on each coordinate vector
is at most one. For a closed ball of center `c` and nonnegative radius
`r`, the polar condition is that the functional's value at `c` plus `r`
times the Euclidean norm of its coefficient vector is at most one. This
gives an explicit polar for the unit disk centered at `(1, 0)`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 14.
-/

@[expose] public section

/-- Each coordinate vector `e_j` belongs to the subprobability simplex `{x | x ≥ 0, ∑ x ≤ 1}`. -/
private lemma single_one_mem_subprobabilitySimplex (n : ℕ) (j : Fin n) :
    (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈
      {x : EuclideanSpace ℝ (Fin n) |
        (∀ j, 0 ≤ x j) ∧ (Finset.univ.sum (fun j => x j)) ≤ (1 : ℝ)} := by
  constructor
  · intro i
    by_cases h : i = j
    · subst h
      simp [PiLp.single_apply]
    · simp [PiLp.single_apply, h]
  · simp [PiLp.single_apply, Finset.sum_ite_eq']


/-- If `φ` is bounded by `1` on all coordinate vectors, then it is bounded by `1` on `C₁`. -/
private lemma le_one_of_forall_single_le_one_of_mem_subprobabilitySimplex {n : ℕ}
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (hφ : ∀ j : Fin n, φ (EuclideanSpace.single j (1 : ℝ)) ≤ 1)
    (hxnonneg : ∀ j : Fin n, 0 ≤ x j)
    (hxsum : (Finset.univ.sum fun j : Fin n => x j) ≤ (1 : ℝ)) :
    φ x ≤ 1 := by
  classical
  -- Expand `φ x` into a coordinate sum and bound termwise using `hxnonneg`.
  rw [EuclideanSpace.dual_apply_eq_sum_mul_single (φ := φ) (x := x)]
  have hle :
      (Finset.univ.sum fun i : Fin n => x i * φ (EuclideanSpace.single i (1 : ℝ))) ≤
        Finset.univ.sum fun i : Fin n => x i * (1 : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_left (hφ i) (hxnonneg i)
  have hle' :
      (Finset.univ.sum fun i : Fin n => x i * φ (EuclideanSpace.single i (1 : ℝ))) ≤
        Finset.univ.sum fun i : Fin n => x i := by
    simpa [mul_one] using hle
  exact le_trans hle' hxsum

/-- The algebraic unit polar of the Euclidean subprobability simplex consists of the
linear functionals whose value on each standard coordinate vector is at most one. -/
theorem polar_subprobabilitySimplex_eq (n : ℕ) :
    let C₁ : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | (∀ j, 0 ≤ x j) ∧ (Finset.univ.sum (fun j => x j)) ≤ (1 : ℝ)}
    polar (E := EuclideanSpace ℝ (Fin n)) C₁ =
      {φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) |
        ∀ j, φ (EuclideanSpace.single j (1 : ℝ)) ≤ 1} := by
  classical
  -- Unfold the `let`-bound definition of `C₁`.
  simp
  set C₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | (∀ j, 0 ≤ x j) ∧ (Finset.univ.sum (fun j => x j)) ≤ (1 : ℝ)}
  ext φ
  constructor
  · intro hφ j
    have hφ' : ∀ x ∈ C₁, φ x ≤ 1 :=
      (mem_polar_iff (E := EuclideanSpace ℝ (Fin n)) (C := C₁) (φ := φ)).1 hφ
    have hjmem : EuclideanSpace.single j (1 : ℝ) ∈ C₁ := by
      simpa [C₁] using single_one_mem_subprobabilitySimplex (n := n) j
    exact hφ' _ hjmem
  · intro hφ
    refine
      (mem_polar_iff (E := EuclideanSpace ℝ (Fin n)) (C := C₁) (φ := φ)).2 ?_
    intro x hx
    rcases (show (∀ j, 0 ≤ x j) ∧ (Finset.univ.sum (fun j => x j)) ≤ (1 : ℝ) by
      simpa [C₁] using hx) with
      ⟨hxnonneg, hxsum⟩
    exact le_one_of_forall_single_le_one_of_mem_subprobabilitySimplex (φ := φ) (x := x) hφ hxnonneg hxsum

/-- Expanding the squared distance from the center `(1,0)` gives the defining quadratic
expression for the shifted unit disk. -/
private lemma norm_sq_sub_single_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 = (x 0 - 1) ^ 2 + (x 1) ^ 2 := by
  classical
  -- Expand the `ℓ2` norm in coordinates.
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, Fin.sum_univ_two]

/-- Membership in the shifted unit disk is equivalent to being within distance `1` from the center `(1,0)`. -/
private lemma mem_shiftedUnitDisk_iff_norm_sub_le (x : EuclideanSpace ℝ (Fin 2)) :
    ((x 0 - 1) ^ 2 + (x 1) ^ 2 ≤ (1 : ℝ)) ↔ ‖x - EuclideanSpace.single 0 (1 : ℝ)‖ ≤ 1 := by
  constructor
  · intro hx
    have hx' : ‖x - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      -- Rewrite the defining inequality as a squared norm inequality.
      simpa [norm_sq_sub_single_zero (x := x)] using hx
    have hx'' : |‖x - EuclideanSpace.single 0 (1 : ℝ)‖| ≤ |(1 : ℝ)| := (sq_le_sq).1 hx'
    simpa [abs_of_nonneg (norm_nonneg _)] using hx''
  · intro hx
    have hx' : ‖x - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      -- Square both sides, using that `‖x - c‖ ≥ 0`.
      simpa [pow_two] using
        (mul_le_mul hx hx (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ (1 : ℝ)))
    -- Rewrite back to the defining inequality.
    simpa [norm_sq_sub_single_zero (x := x)] using hx'

/-- A functional belongs to the unit polar of a closed ball if the sum of its
value at the center and the radius times its coefficient norm is at most one. -/
private theorem mem_polar_closedBall_of_support_bound {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))
    (hφ : φ c + r * ‖EuclideanSpace.dualCoeffVector φ‖ ≤ 1) :
    φ ∈ polar (Metric.closedBall c r) := by
  refine mem_polar_iff.mpr fun x hx => ?_
  have hxnorm : ‖x - c‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  calc
    φ x = φ c + φ (x - c) := by
      rw [← map_add, add_comm c, sub_add_cancel]
    _ = φ c + inner ℝ (x - c) (EuclideanSpace.dualCoeffVector φ) := by
      rw [EuclideanSpace.dual_apply_eq_inner_dualCoeffVector φ (x - c)]
    _ ≤ φ c + ‖x - c‖ * ‖EuclideanSpace.dualCoeffVector φ‖ :=
      add_le_add_right (real_inner_le_norm _ _) _
    _ ≤ φ c + r * ‖EuclideanSpace.dualCoeffVector φ‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_right hxnorm (norm_nonneg _)) _
    _ ≤ 1 := hφ

/-- Testing a functional on a closed ball of nonnegative radius bounds the sum
of its value at the center and the radius times its coefficient norm. -/
private theorem support_bound_of_mem_polar_closedBall {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 ≤ r)
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))
    (hφ : φ ∈ polar (Metric.closedBall c r)) :
    φ c + r * ‖EuclideanSpace.dualCoeffVector φ‖ ≤ 1 := by
  have hle := mem_polar_iff.mp hφ
  set v := EuclideanSpace.dualCoeffVector φ
  by_cases hv : v = 0
  · simpa [hv] using hle c (Metric.mem_closedBall_self hr)
  · have hvnorm : ‖v‖ ≠ 0 := fun h => hv (norm_eq_zero.mp h)
    let u : EuclideanSpace ℝ (Fin n) := (r / ‖v‖) • v
    have hu : ‖u‖ = r := by
      rw [show u = (r / ‖v‖) • v from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr (norm_nonneg _)), div_mul_cancel₀ _ hvnorm]
    have hx : c + u ∈ Metric.closedBall c r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
        (le_of_eq hu : ‖u‖ ≤ r)
    have hinter : inner ℝ u v = r * ‖v‖ := by
      change inner ℝ ((r / ‖v‖) • v) v = _
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        div_mul_cancel₀ _ hvnorm]
    have hu_eval : φ u = r * ‖v‖ :=
      (EuclideanSpace.dual_apply_eq_inner_dualCoeffVector φ u).trans hinter
    simpa only [map_add, hu_eval] using hle (c + u) hx

/-- For a closed Euclidean ball of nonnegative radius, an algebraic functional
is in the unit polar exactly when its value at the center plus the radius
times the norm of its coefficient vector is at most one. -/
theorem mem_polar_closedBall_iff {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 ≤ r)
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) :
    φ ∈ polar (Metric.closedBall c r) ↔ φ c + r * ‖EuclideanSpace.dualCoeffVector φ‖ ≤ 1 :=
  ⟨support_bound_of_mem_polar_closedBall c r hr φ, mem_polar_closedBall_of_support_bound c r φ⟩

/-- The algebraic unit polar of the disk `(x₀ - 1)^2 + x₁^2 ≤ 1` consists
of the functionals whose first coordinate plus their coefficient norm is at most one. -/
theorem polar_shiftedUnitDisk_eq :
    let C₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | (x 0 - 1) ^ 2 + (x 1) ^ 2 ≤ (1 : ℝ)}
    polar (E := EuclideanSpace ℝ (Fin 2)) C₃ =
      {φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)) |
        φ (EuclideanSpace.single 0 (1 : ℝ)) + ‖EuclideanSpace.dualCoeffVector φ‖ ≤ 1} := by
  have hball :
      {x : EuclideanSpace ℝ (Fin 2) | (x 0 - 1) ^ 2 + (x 1) ^ 2 ≤ (1 : ℝ)} =
        Metric.closedBall (EuclideanSpace.single 0 (1 : ℝ)) 1 := by
    ext x
    simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm] using
      mem_shiftedUnitDisk_iff_norm_sub_le x
  change polar _ = _
  rw [hball]
  ext φ
  simpa only [Set.mem_ofPred_eq, one_mul] using
    mem_polar_closedBall_iff (EuclideanSpace.single 0 (1 : ℝ)) 1 zero_le_one φ
