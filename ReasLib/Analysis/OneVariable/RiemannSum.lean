/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Order.UpperLower
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Uniform-grid Riemann sums on the unit interval

For a function with Lipschitz constant `L` on `[0, 1]`, the right-endpoint sum on `N`
equal cells differs from the integral by at most `L / (2 * N)`. On an individual cell,
the rectangle error can also be bounded by the cell width times the integral of the
norm of the derivative. For bounded continuous functions, the uniform-grid sums that
include both endpoints converge to the integral over `[0, 1]`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 1.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

public section

namespace ReasLib.OneVariable

/-- The right-endpoint uniform-grid Riemann sum on the unit interval for a
positive grid count `N`. -/
noncomputable def rightEndpointUniformGridRiemannSum (f : ℝ → ℝ) (N : ℕ+) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range (N : ℕ), f ((i + 1 : ℝ) / N)

/-- Unfolding formula for the right-endpoint uniform-grid Riemann sum. -/
theorem rightEndpointUniformGridRiemannSum_def (f : ℝ → ℝ) (N : ℕ+) :
    rightEndpointUniformGridRiemannSum f N =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range (N : ℕ), f ((i + 1 : ℝ) / N) := by
  simp [rightEndpointUniformGridRiemannSum]

open MeasureTheory
open scoped Interval

/-- For `a ≤ b` and a function continuous on `[a,b]` with integrable derivative on the cell,
the right-endpoint rectangle error is bounded by the cell width times the integral of the derivative norm. -/
lemma rightEndpointCellError_le_mul_integral_norm_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ‖(b - a) * f b - ∫ x in a..b, f x‖ ≤ (b - a) * ∫ x in a..b, ‖f' x‖ := by
  -- Rewrite the cell defect as an integral of the endpoint displacement, then bound that
  -- displacement uniformly on the whole cell by the total derivative mass on `[a, b]`.
  have hfInt : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
  have hconstInt : IntervalIntegrable (fun _ : ℝ ↦ f b) volume a b := by simp
  have hnormInt : IntervalIntegrable (fun x ↦ ‖f' x‖) volume a b := hint.norm
  have hpoint :
      ∀ x ∈ Set.Ioc a b, ‖f b - f x‖ ≤ ∫ t in a..b, ‖f' t‖ := by
    intro x hx
    have hax : a ≤ x := hx.1.le
    have hxb : x ≤ b := hx.2
    have hcontTail : ContinuousOn f (Set.Icc x b) := hcont.mono (Set.Icc_subset_Icc hax le_rfl)
    have hderivTail : DifferentiableOn ℝ f (Set.Ioo x b) := by
      intro t ht
      exact (hderiv t ⟨lt_of_le_of_lt hax ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    have hnormIntTail : IntervalIntegrable (fun t ↦ ‖f' t‖) volume x b := by
      refine hnormInt.mono_set ?_
      rw [Set.uIcc_of_le hxb, Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc hax le_rfl
    have hnormIntLeft : IntervalIntegrable (fun t ↦ ‖f' t‖) volume a x := by
      refine hnormInt.mono_set ?_
      rw [Set.uIcc_of_le hax, Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc le_rfl hxb
    have hdisp :
        ‖f b - f x‖ ≤ ∫ t in x..b, ‖f' t‖ := by
      refine norm_sub_le_integral_of_norm_deriv_le_of_le hxb hcontTail hderivTail ?_ hnormIntTail
      refine Filter.Eventually.of_forall ?_
      intro t ht
      simp [(hderiv t ⟨lt_of_le_of_lt hax ht.1, ht.2⟩).deriv]
    have htail_le :
        ∫ t in x..b, ‖f' t‖ ≤ ∫ t in a..b, ‖f' t‖ := by
      have hsplit :
          (∫ t in a..x, ‖f' t‖) + ∫ t in x..b, ‖f' t‖ = ∫ t in a..b, ‖f' t‖ := by
        simpa using intervalIntegral.integral_add_adjacent_intervals hnormIntLeft hnormIntTail
      have hleft_nonneg : 0 ≤ ∫ t in a..x, ‖f' t‖ := by
        exact intervalIntegral.integral_nonneg hax (fun t _ ↦ norm_nonneg _)
      linarith
    exact hdisp.trans htail_le
  have hdefect :
      (b - a) * f b - ∫ x in a..b, f x = ∫ x in a..b, (f b - f x) := by
    -- Pull the constant sample term inside the cell integral.
    rw [intervalIntegral.integral_sub hconstInt hfInt, intervalIntegral.integral_const, smul_eq_mul]
  have hnormBound :
      ‖∫ x in a..b, (f b - f x)‖ ≤ ∫ x in a..b, ∫ t in a..b, ‖f' t‖ := by
    have hconstBound :
        IntervalIntegrable (fun _ : ℝ ↦ ∫ t in a..b, ‖f' t‖) volume a b := by
      simp
    refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hconstBound
    refine Filter.Eventually.of_forall ?_
    intro x hx
    simpa using hpoint x hx
  rw [hdefect]
  calc
    ‖∫ x in a..b, (f b - f x)‖ ≤ ∫ x in a..b, ∫ t in a..b, ‖f' t‖ := hnormBound
    _ = (b - a) * ∫ x in a..b, ‖f' x‖ := by rw [intervalIntegral.integral_const, smul_eq_mul]

open Filter Bornology Submodule Pointwise
open scoped BigOperators Topology Pointwise

/-- The unique-coordinate map takes the Lebesgue integral over the one-dimensional unit box
to the Lebesgue integral over the closed unit interval in `ℝ`. -/
private lemma liftedUnitIntervalIntegral_eq_restrictVolumeIntegral (f : BoundedContinuousFunction ℝ ℝ) :
    (∫ y in Set.Icc ![(0 : ℝ)] ![1], f (y 0) ∂volume) = ∫ x in Set.Icc (0 : ℝ) 1, f x ∂volume := by
  let g : (Fin 1 → ℝ) → ℝ := fun y ↦ f (y 0)
  have h_transport : ∀ (u v : Fin 1 → ℝ) (h : (Fin 1 → ℝ) → ℝ),
      ∫ y in Set.Icc u v, h y ∂volume = ∫ x in Set.Icc (u 0) (v 0), h (fun _ ↦ x) ∂volume :=
    fun u v h ↦ by
      -- The unique coordinate measurable equivalence preserves volume and sends the box interval to
      -- the corresponding real interval.
      convert
        (((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
          (MeasurableEquiv.measurableEmbedding _) h _).symm
      · exact ((OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc u v).symm
      · rfl
  simpa [g] using h_transport ![(0 : ℝ)] ![1] g

/-- Summing over the lattice points of the one-dimensional closed unit box with mesh `1 / m`
is equivalent to summing over the points `k / m` for `k : Fin (m + 1)`. -/
private lemma tsum_liftedUnitInterval_eq_sum (f : BoundedContinuousFunction ℝ ℝ) (m : ℕ) [NeZero m] :
    (∑' y : ↑(Set.Icc ![(0 : ℝ)] ![1] ∩
        ((m : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 1))))), f (y.1 0)) =
      ∑ k : Fin (m + 1), f ((k : ℝ) / (m : ℝ)) := by
  let s : Set (Fin 1 → ℝ) :=
    Set.Icc ![(0 : ℝ)] ![1] ∩
      ((m : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 1))))
  let meshPoint : Fin (m + 1) → s := fun k ↦
    ⟨fun _ ↦ (k : ℝ) / (m : ℝ), by
      constructor
      · -- Proof comment: the point `k / m` lies in `[0,1]` because `0 ≤ k ≤ m`.
        constructor <;> intro i <;> fin_cases i
        · exact div_nonneg (by positivity) (by positivity)
        · have hk_le : (k : ℝ) ≤ m := by
            exact_mod_cast Nat.le_of_lt_succ k.2
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero m)
          have hdiv : (k : ℝ) / (m : ℝ) ≤ 1 := by
            refine (div_le_iff₀ hm_pos).2 ?_
            simpa using hk_le
          simpa using hdiv
      · -- Multiplying a coordinate by `m` recovers the integer `k`.
        rw [← Submodule.coe_pointwise_smul]
        refine BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun _ ↦ ⟨(k : ℤ), ?_⟩
        change ((k : ℤ) : ℝ) = (m : ℝ) * ((k : ℝ) / (m : ℝ))
        rw [Int.cast_natCast, ← mul_div_assoc,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]⟩
  have hmesh_injective : Function.Injective meshPoint := by
    intro k₁ k₂ hk
    apply Fin.ext
    have hcoord := congrArg (fun y : s ↦ y.1 0) hk
    simpa [meshPoint] using (div_left_inj' (Nat.cast_ne_zero.mpr (NeZero.ne m))).mp hcoord
  have hmesh_surjective : Function.Surjective meshPoint := by
    intro y
    have hyIcc : y.1 ∈ Set.Icc ![(0 : ℝ)] ![1] := y.2.1
    have hySpan :
        y.1 ∈ ((m : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 1)))) := y.2.2
    let a : ℤ := BoxIntegral.unitPartition.index m y.1 0 + 1
    have hcoord :
        ((a : ℝ) / (m : ℝ)) = y.1 0 := by
      have htag :=
        congrArg (fun x : Fin 1 → ℝ ↦ x 0)
          (BoxIntegral.unitPartition.tag_index_eq_self_of_mem_smul_span (n := m) hySpan)
      simpa [a, BoxIntegral.unitPartition.tag_apply] using htag
    have hy0_nonneg : 0 ≤ y.1 0 := by
      simpa [Set.mem_Icc, Pi.le_def] using hyIcc.1 0
    have hy0_le_one : y.1 0 ≤ 1 := by
      simpa [Set.mem_Icc, Pi.le_def] using hyIcc.2 0
    have hmul : (a : ℝ) = y.1 0 * (m : ℝ) := by
      exact (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne m))).mp (by simpa [mul_comm] using hcoord)
    have ha_nonneg : 0 ≤ a := by
      have hreal : (0 : ℝ) ≤ a := by
        nlinarith [hmul, hy0_nonneg]
      exact_mod_cast hreal
    have ha_le : a ≤ m := by
      have hreal : (a : ℝ) ≤ m := by
        nlinarith [hmul, hy0_le_one]
      exact_mod_cast hreal
    have hk_int : (Int.toNat a : ℤ) ≤ m := by
      rw [Int.toNat_of_nonneg ha_nonneg]
      exact ha_le
    have hk_le : Int.toNat a ≤ m := by
      exact_mod_cast hk_int
    have hk_lt : Int.toNat a < m + 1 := lt_of_le_of_lt hk_le (Nat.lt_succ_self m)
    have htoNat_cast : ((Int.toNat a : ℕ) : ℝ) = a := by
      exact_mod_cast (Int.toNat_of_nonneg ha_nonneg)
    refine ⟨⟨Int.toNat a, hk_lt⟩, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    calc
      ((Int.toNat a : ℕ) : ℝ) / (m : ℝ) = (a : ℝ) / (m : ℝ) := by
        rw [htoNat_cast]
      _ = y.1 0 := hcoord
  let e : Fin (m + 1) ≃ s := Equiv.ofBijective meshPoint ⟨hmesh_injective, hmesh_surjective⟩
  calc
    ∑' y : s, f (y.1 0) = ∑' k : Fin (m + 1), f ((e k).1 0) :=
      (e.tsum_eq fun y : s ↦ f (y.1 0)).symm
    _ = ∑ k : Fin (m + 1), f ((k : ℝ) / (m : ℝ)) := by
      rw [tsum_fintype]
      rfl

/-- For a bounded continuous real-valued function, the Riemann sums over both endpoints and
all interior points of the uniform mesh of width `1 / (n + 1)` converge to its Lebesgue
integral over `[0, 1]`. -/
lemma tendsto_unitIntervalClosedGridRiemannSum (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) * ∑ k : Fin (n + 2), f ((k : ℝ) / (n + 1 : ℝ)))
      atTop (𝓝 (∫ x in Set.Icc (0 : ℝ) 1, f x ∂volume)) := by
  let g : (Fin 1 → ℝ) → ℝ := fun y ↦ f (y 0)
  have hg : Continuous g := by
    -- Proof comment: the lifted test function is continuous because it is the composition of `f`
    -- with the unique-coordinate evaluation map.
    exact f.continuous.comp (continuous_apply 0)
  have hbox :
      Tendsto
        (fun m : ℕ ↦
          (∑' y : ↑(Set.Icc ![(0 : ℝ)] ![1] ∩
              ((m : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 1))))), g y) /
            m ^ Fintype.card (Fin 1))
        atTop (𝓝 (∫ y in Set.Icc ![(0 : ℝ)] ![1], g y ∂volume)) := by
    -- Proof comment: this is the one-dimensional specialization of the unit-partition lattice
    -- convergence theorem on `Fin 1 → ℝ`.
    refine tendsto_tsum_div_pow_atTop_integral
      (s := Set.Icc ![(0 : ℝ)] ![1]) (F := g) hg ?_ ?_ ?_
    · simpa using (isCompact_Icc : IsCompact (Set.Icc ![(0 : ℝ)] ![1])).isBounded
    · simp only [measurableSet_Icc]
    · simpa using
        (Set.OrdConnected.null_frontier
          (Set.ordConnected_Icc :
            Set.OrdConnected (Set.Icc ![(0 : ℝ)] ![1] : Set (Fin 1 → ℝ))))
  have hshift := hbox.comp (tendsto_add_atTop_nat 1)
  -- Proof comment: shifting from `m` to `n + 1` avoids the singular denominator at `m = 0` and
  -- matches the textbook indexing of the mesh measures.
  convert hshift using 1
  · ext n
    simp [Function.comp, g, pow_one, div_eq_mul_inv, mul_comm, tsum_liftedUnitInterval_eq_sum]
  · simpa [g] using (liftedUnitIntervalIntegral_eq_restrictVolumeIntegral f).symm

section

open intervalIntegral

variable (f : ℝ → ℝ) (L : NNReal) (N : ℕ+)
variable (hLip : LipschitzOnWith L f (Set.Icc (0 : ℝ) 1))

include hLip

/-- For a Lipschitz function on `[0, 1]`, the integral minus the right-endpoint Riemann sum
is the sum of the interval integrals of the deviations from the sampled values on the uniform cells. -/
-- Proof idea: decompose `∫_0^1 f` into adjacent intervals, unfold the sampled sum, and rewrite
-- each cell contribution by subtracting the corresponding constant right-endpoint sample.
private lemma uniformGridRiemannSum_error_eq_sum_cell_integrals :
    (∫ x in (0 : ℝ)..1, f x) - rightEndpointUniformGridRiemannSum f N =
      ∑ i ∈ Finset.range (N : ℕ), ∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N),
        (f x - f ((i + 1 : ℝ) / N)) := by
  have hN_pos : 0 < (N : ℝ) := by
    exact_mod_cast N.pos
  have hcell_int : ∀ k < (N : ℕ), IntervalIntegrable f volume ((k : ℝ) / N) (((k + 1 : ℝ) / N)) := by
    intro k hk
    refine ((LipschitzOnWith.continuousOn hLip).mono ?_).intervalIntegrable_of_Icc ?_
    · exact Set.Icc_subset_Icc (by positivity) (by
        have hk' : (k + 1 : ℝ) ≤ N := by
          exact_mod_cast Nat.succ_le_of_lt hk
        exact (div_le_iff₀ hN_pos).2 (by simpa using hk'))
    · exact div_le_div_of_nonneg_right (by
        exact_mod_cast Nat.le_succ k) (le_of_lt hN_pos)
  let a : ℕ → ℝ := fun k => (k : ℝ) / N
  have hpartition :
      ∑ k ∈ Finset.range (N : ℕ), ∫ x in (k : ℝ) / N..((k + 1 : ℝ) / N), f x
        = ∫ x in (0 : ℝ)..1, f x := by
    -- First split the integral into the adjacent uniform cells.
    have hcells : ∀ k < (N : ℕ), IntervalIntegrable f volume (a k) (a (k + 1)) := by
      intro k hk
      simpa only [a, Nat.cast_succ] using hcell_int k hk
    simpa only [a, Nat.cast_succ, Nat.cast_zero, zero_div, div_self (ne_of_gt hN_pos)]
      using sum_integral_adjacent_intervals hcells
  -- Then match each cell integral against the sampled value at the right endpoint.
  rw [← hpartition, rightEndpointUniformGridRiemannSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hf_cell := hcell_int i (by simpa using hi)
  have hconst_cell :
      IntervalIntegrable (fun _ : ℝ ↦ f ((i + 1 : ℝ) / N)) volume ((i : ℝ) / N) (((i + 1 : ℝ) / N)) := by
    simp
  have hstep : (i + 1 : ℝ) / N - (i : ℝ) / N = 1 / (N : ℝ) := by
    rw [← sub_div]
    ring
  rw [intervalIntegral.integral_sub hf_cell hconst_cell, intervalIntegral.integral_const,
    smul_eq_mul, hstep]

/-- On each uniform cell, the absolute deviation from the right-endpoint sample is bounded
by the Lipschitz constant times the distance to that endpoint. -/
-- Proof idea: place both points in `[0, 1]`, apply the Lipschitz estimate, and simplify the
-- resulting distance because points in the cell lie to the left of the right endpoint.
private lemma abs_cell_integrand_le_right_endpoint_distance {i : ℕ} (hi : i < (N : ℕ)) {x : ℝ}
    (hx : x ∈ Set.Icc ((i : ℝ) / N) (((i + 1 : ℝ) / N))) :
    |f x - f ((i + 1 : ℝ) / N)| ≤ (L : ℝ) * ((((i + 1 : ℝ) / N) - x)) := by
  have hN_pos : 0 < (N : ℝ) := by
    exact_mod_cast N.pos
  have hx_unit : x ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_trans (by positivity) hx.1
    · have hupper : (((i + 1 : ℝ) / N) : ℝ) ≤ 1 := by
        have hi' : (i + 1 : ℝ) ≤ N := by
          exact_mod_cast Nat.succ_le_of_lt hi
        exact (div_le_iff₀ hN_pos).2 (by simpa using hi')
      exact le_trans hx.2 hupper
  have hright_unit : ((i + 1 : ℝ) / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · have hi' : (i + 1 : ℝ) ≤ N := by
        exact_mod_cast Nat.succ_le_of_lt hi
      exact (div_le_iff₀ hN_pos).2 (by simpa using hi')
  have hdist := LipschitzOnWith.dist_le_mul hLip x hx_unit ((i + 1 : ℝ) / N) hright_unit
  have hdist' : |f x - f ((i + 1 : ℝ) / N)| ≤ (L : ℝ) * |x - ((i + 1 : ℝ) / N)| := by
    simpa [Real.dist_eq] using hdist
  simpa [abs_of_nonpos (sub_nonpos.mpr hx.2)] using hdist'

/-- The integral of the distance-to-right-endpoint profile on one
uniform cell equals the corresponding triangle area. -/
-- Proof idea: integrate the affine function by splitting it into a constant part minus `x`, then
-- normalize the resulting expression algebraically.
private lemma integral_right_endpoint_minus_id_eq_half_inv_sq {i : ℕ} :
    (∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N), ((i + 1 : ℝ) / N) - x) =
      1 / (2 * (N : ℝ)^2) := by
  have hN_ne : (N : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt N.pos
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const, integral_id]
    have hstep : (((i + 1 : ℝ) / N) - ((i : ℝ) / N)) = 1 / (N : ℝ) := by
      field_simp [hN_ne]
      ring
    have hsquare : (((i + 1 : ℝ) / N) ^ 2 - ((i : ℝ) / N) ^ 2) = (2 * i + 1 : ℝ) / (N : ℝ)^2 := by
      field_simp [hN_ne]
      ring
    rw [hstep, hsquare]
    simp [smul_eq_mul]
    field_simp [hN_ne]
    ring
  · simp
  · exact continuousOn_id.intervalIntegrable

/-- For a function with Lipschitz constant `L` on `[0, 1]`, each of its `N` uniform cells
contributes at most `L / (2 N^2)` to the absolute quadrature error. -/
-- Proof idea: bound the absolute value of the cell integral by the integral of the absolute value,
-- compare pointwise with the Lipschitz triangle profile, and evaluate that profile exactly.
private lemma cell_error_le_half_l_over_N_sq {i : ℕ} (hi : i < (N : ℕ)) :
    |∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N), (f x - f ((i + 1 : ℝ) / N))|
      ≤ (L : ℝ) / (2 * (N : ℝ)^2) := by
  have hN_pos : 0 < (N : ℝ) := by
    exact_mod_cast N.pos
  have hcont_cell : ContinuousOn (fun x : ℝ ↦ f x - f ((i + 1 : ℝ) / N))
      (Set.Icc ((i : ℝ) / N) (((i + 1 : ℝ) / N))) := by
    exact ((LipschitzOnWith.continuousOn hLip).mono (Set.Icc_subset_Icc (by positivity) (by
      have hi' : (i + 1 : ℝ) ≤ N := by
        exact_mod_cast Nat.succ_le_of_lt hi
      exact (div_le_iff₀ hN_pos).2 (by simpa using hi')))).sub continuousOn_const
  have hcell_int : IntervalIntegrable (fun x : ℝ ↦ f x - f ((i + 1 : ℝ) / N)) volume
      ((i : ℝ) / N) (((i + 1 : ℝ) / N)) :=
    hcont_cell.intervalIntegrable_of_Icc
      (div_le_div_of_nonneg_right (by
        exact_mod_cast Nat.le_succ i) (le_of_lt hN_pos))
  have hab : ((i : ℝ) / N : ℝ) ≤ ((i + 1 : ℝ) / N : ℝ) := by
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast Nat.le_succ i) (le_of_lt hN_pos)
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun x : ℝ ↦ f x - f ((i + 1 : ℝ) / N)) hab
  have hmono :
      ∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N), |f x - f ((i + 1 : ℝ) / N)|
        ≤ ∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N), (L : ℝ) * ((((i + 1 : ℝ) / N) - x)) := by
    -- The Lipschitz estimate gives a pointwise majorant on the entire cell.
    refine intervalIntegral.integral_mono_on hab ?_ ?_ ?_
    · exact hcell_int.abs
    · exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable_of_Icc hab
    · intro x hx
      exact abs_cell_integrand_le_right_endpoint_distance f L N hLip hi (by simpa using hx)
  calc
    |∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N), (f x - f ((i + 1 : ℝ) / N))|
      ≤ ∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N), |f x - f ((i + 1 : ℝ) / N)| := habs
    _ ≤ ∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N), (L : ℝ) * ((((i + 1 : ℝ) / N) - x)) := hmono
    _ = (L : ℝ) / (2 * (N : ℝ)^2) := by
      rw [intervalIntegral.integral_const_mul, integral_right_endpoint_minus_id_eq_half_inv_sq f L N hLip (i := i)]
      ring_nf

/-- If `f` is Lipschitz on `[0, 1]` with constant `L`, then the right-endpoint
uniform-grid Riemann sum with `N` subintervals approximates the integral over `[0, 1]` with error
at most `L / (2 N)`. -/
-- Proof sketch: partition `[0, 1]` into the intervals `[(i - 1) / N, i / N]`, rewrite the
-- difference between the integral and the Riemann sum as a sum of cellwise integrals, bound each
-- integrand by the Lipschitz estimate against the right endpoint `i / N`, and compute the
-- resulting triangular-area integral on each cell.
theorem abs_integral_sub_rightEndpointUniformGridRiemannSum_le :
    |(∫ x in (0 : ℝ)..1, f x) - rightEndpointUniformGridRiemannSum f N| ≤ (L : ℝ) / (2 * (N : ℝ)) := by
  -- Rewrite the global error as a sum of cellwise deviations.
  rw [uniformGridRiemannSum_error_eq_sum_cell_integrals f L N hLip]
  calc
    |∑ i ∈ Finset.range (N : ℕ), ∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N),
        (f x - f ((i + 1 : ℝ) / N))|
      ≤ ∑ i ∈ Finset.range (N : ℕ),
          |∫ x in (i : ℝ) / N..((i + 1 : ℝ) / N), (f x - f ((i + 1 : ℝ) / N))| := by
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (N : ℕ), (L : ℝ) / (2 * (N : ℝ)^2) := by
        -- Each cell is controlled by the same triangular-area bound.
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact cell_error_le_half_l_over_N_sq f L N hLip (by simpa using hi)
    _ = (N : ℝ) * ((L : ℝ) / (2 * (N : ℝ)^2)) := by
        simp [Finset.sum_const]
    _ = (L : ℝ) / (2 * (N : ℝ)) := by
        have hN_ne : (N : ℝ) ≠ 0 := by
          exact_mod_cast Nat.ne_of_gt N.pos
        field_simp [hN_ne]

/-- For a function with Lipschitz constant `L` on `[0, 1]` and a positive tolerance `ε`,
the right-endpoint uniform-grid Riemann sum has error at most `ε` if `N ≥ L / (2 ε)`. -/
-- Proof sketch: combine `abs_integral_sub_rightEndpointUniformGridRiemannSum_le` with the numerical
-- inequality `(L : ℝ) / (2 * (N : ℝ)) ≤ ε`, which follows from the lower bound
-- `(L : ℝ) / (2 * ε) ≤ N` when `ε > 0`.
theorem abs_integral_sub_rightEndpointUniformGridRiemannSum_le_eps
    {ε : ℝ} (hε : 0 < ε)
    (hNε : (L : ℝ) / (2 * ε) ≤ (N : ℝ)) :
    |(∫ x in (0 : ℝ)..1, f x) - rightEndpointUniformGridRiemannSum f N| ≤ ε := by
  have hbound : (L : ℝ) / (2 * (N : ℝ)) ≤ ε := by
    -- Convert the lower bound on `N` into the target denominator estimate.
    have hN_pos : 0 < (N : ℝ) := by
      exact_mod_cast N.pos
    have hmul : (L : ℝ) ≤ (N : ℝ) * (2 * ε) := by
      have htwoeps_pos : 0 < 2 * ε := by
        positivity
      have := mul_le_mul_of_nonneg_right hNε (le_of_lt htwoeps_pos)
      have htwoeps_ne : (2 * ε) ≠ 0 := by
        positivity
      rw [div_mul_cancel₀ _ htwoeps_ne] at this
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have htwoN_pos : 0 < 2 * (N : ℝ) := by
      positivity
    exact (div_le_iff₀ htwoN_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)
  have hmain := abs_integral_sub_rightEndpointUniformGridRiemannSum_le (f := f) (L := L) (N := N) hLip
  exact hmain.trans hbound

end

end ReasLib.OneVariable

end
