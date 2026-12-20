/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.FunctionalAnalysis.SequenceSpace.C0.Pairing
public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator
public import ReasLib.MeasureTheory.UnitL2.IntervalCoordinateOperator
public import ReasLib.Topology.RationalTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unit differences for rational-time operators
-/

public section

open Filter Topology

namespace Lorentz

/-- The dual unit difference `e_i^* - e_j^*`. -/
noncomputable def unitDifference (i j : ℕ) : L1Seq :=
  lp.single 1 i (1 : ℝ) - lp.single 1 j (1 : ℝ)

/-- The absolute mass of a difference of two unit coordinates is at most two. -/
theorem norm_unitDifference_le_two (i j : ℕ) : ‖unitDifference i j‖ ≤ 2 := by
  have hone : 0 < (1 : ENNReal) := by norm_num
  have hi : ‖(lp.single 1 i (1 : ℝ) : L1Seq)‖ = 1 := by
    simpa only [norm_one] using
      lp.norm_single (E := fun _ : ℕ ↦ ℝ) hone i (1 : ℝ)
  have hj : ‖(lp.single 1 j (1 : ℝ) : L1Seq)‖ = 1 := by
    simpa only [norm_one] using
      lp.norm_single (E := fun _ : ℕ ↦ ℝ) hone j (1 : ℝ)
  have h := norm_sub_le (lp.single 1 i (1 : ℝ) : L1Seq) (lp.single 1 j (1 : ℝ))
  rw [hi, hj] at h
  simpa only [unitDifference, one_add_one_eq_two] using h

/-- The interval-coordinate component of a unit difference is the difference
of the two rational interval vectors. -/
theorem intervalCoordinate_unitDifference (i j : ℕ) :
    L1Seq.intervalCoordinateOperator (unitDifference i j) =
      UnitL2.rationalIntervalVec i - UnitL2.rationalIntervalVec j := by
  unfold unitDifference
  rw [map_sub, L1Seq.intervalCoordinateOperator_apply_single,
    L1Seq.intervalCoordinateOperator_apply_single]

/-- The norm of the interval-coordinate image of a unit difference is the square
root of the absolute difference of the two rational times. -/
theorem norm_intervalCoordinate_unitDifference (i j : ℕ) :
    ‖L1Seq.intervalCoordinateOperator (unitDifference i j)‖ =
      Real.sqrt |rationalTime i - rationalTime j| := by
  rw [intervalCoordinate_unitDifference]
  simpa only [UnitL2.rationalIntervalVec] using
    (UnitL2.norm_sub_intervalVec
      (⟨rationalTime i, (rationalTime_mem_Ioo i).1.le,
        (rationalTime_mem_Ioo i).2.le⟩ : unitInterval)
      (⟨rationalTime j, (rationalTime_mem_Ioo j).1.le,
        (rationalTime_mem_Ioo j).2.le⟩ : unitInterval))

/-- When the rational times indexed by `φ` converge to the `i`th time, the
interval-coordinate norms of the corresponding unit differences tend to zero. -/
theorem tendsto_norm_intervalCoordinate_unitDifference
    (i : ℕ) {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto (rationalTime ∘ φ) Filter.atTop
      (𝓝 (rationalTime i))) :
    Filter.Tendsto
      (fun n ↦ ‖L1Seq.intervalCoordinateOperator
        (unitDifference i (φ n))‖)
      Filter.atTop (𝓝 0) := by
  have hdiff : Filter.Tendsto
      (fun n ↦ |rationalTime i - rationalTime (φ n)|)
      Filter.atTop (𝓝 0) := by
    have hsub : Filter.Tendsto
        (fun n ↦ rationalTime i - rationalTime (φ n))
        Filter.atTop (𝓝 0) := by
      have hconst : Filter.Tendsto (fun _ : ℕ ↦ rationalTime i)
          Filter.atTop (𝓝 (rationalTime i)) := tendsto_const_nhds
      simpa only [Function.comp_apply, sub_self] using
        (hconst.sub hφ)
    simpa only [abs_zero] using hsub.abs
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdiff
  simpa only [norm_intervalCoordinate_unitDifference, Real.sqrt_zero,
    Function.comp_def] using hsqrt

/-- Unit differences of arbitrarily small interval norm can be placed beyond
any finite prefix. -/
theorem exists_remote_unitDifference_norm_lt (q N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, N < j ∧ ‖L1Seq.intervalCoordinateOperator (unitDifference q j)‖ < ε := by
  obtain ⟨φ, hφ, ht⟩ := exists_strictMono_rationalTime_tendsto (rationalTime q)
    (Set.Ioo_subset_Icc_self (rationalTime_mem_Ioo q))
  have hn := tendsto_norm_intervalCoordinate_unitDifference q ht
  have he : ∀ᶠ n in atTop,
      ‖L1Seq.intervalCoordinateOperator (unitDifference q (φ n))‖ < ε :=
    hn.eventually (gt_mem_nhds hε)
  have hj : ∀ᶠ n in atTop, N < φ n :=
    hφ.tendsto_atTop.eventually (eventually_gt_atTop N)
  obtain ⟨n, hne, hnj⟩ := (he.and hj).exists
  exact ⟨φ n, hnj, hne⟩

/-- Pairing with a unit difference reads the corresponding coordinate
difference. -/
theorem pairingL_unitDifference (x : C0Seq) (i j : ℕ) :
    C0Seq.pairingL x (unitDifference i j) = x i - x j := by
  unfold unitDifference
  rw [map_sub, C0Seq.pairingL_lpSingle_apply, C0Seq.pairingL_lpSingle_apply]
  simp only [mul_one]

/-- The diagonal coordinate of the triangular operator on a forward unit
difference records the jump in its interval kernel. -/
theorem positiveOperator_unitDifference_apply_left (i j : ℕ) (hij : i < j) :
    L1Seq.positiveOperator (unitDifference i j) i =
      rationalTime i - 2 * min (rationalTime i) (rationalTime j) := by
  have hne : i ≠ j := ne_of_lt hij
  have hji : j ≠ i := Ne.symm hne
  have hdiag : unitDifference i j i = 1 := by
    simp [unitDifference, lp.single_apply, hne]
  have htail : (∑' m : ℕ, if i < m then min (rationalTime i) (rationalTime m) *
      unitDifference i j m else 0) = -min (rationalTime i) (rationalTime j) := by
    rw [tsum_eq_single j]
    · simp [hij, unitDifference, lp.single_apply, hji]
    · intro m hm
      by_cases hmi : m = i
      · subst m
        simp
      · simp [unitDifference, lp.single_apply, hm, hmi]
  rw [L1Seq.positiveOperator_apply, hdiag, htail]
  ring

/-- Close forward interval endpoints force a sizeable negative diagonal
coordinate of the operator on their unit difference. -/
theorem positiveOperator_unitDifference_apply_left_lt (i j : ℕ) (hij : i < j)
    (hclose : |rationalTime i - rationalTime j| < rationalTime i / 4) :
    L1Seq.positiveOperator (unitDifference i j) i < -rationalTime i / 2 := by
  rw [positiveOperator_unitDifference_apply_left i j hij]
  have ht := (rationalTime_mem_Ioo i).1
  have hdiff := (abs_lt.mp hclose).2
  have hm : 3 * rationalTime i / 4 < min (rationalTime i) (rationalTime j) := by
    apply lt_min
    · linarith
    · linarith
  linarith

end Lorentz
