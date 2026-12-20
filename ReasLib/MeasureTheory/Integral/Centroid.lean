/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Volume of centered convex sets on the real line

A nondegenerate interval whose Lebesgue average of the identity is zero has half
its length in the nonpositive half-line. The module derives the bound
`1 - Real.exp (-1)` on that volume fraction, also treating degenerate closed
intervals, and extends the bound to convex sets of finite positive volume by
identifying them almost everywhere with their bounding intervals.
-/

public section

open MeasureTheory
open scoped Interval

/-- For an ordered closed real interval with zero Lebesgue set average of the identity,
the volume fraction on the nonpositive half-line is at most `1 - Real.exp (-1)`.
The fraction is one half for distinct endpoints and zero for equal endpoints. -/
theorem Real.volumeRatio_Icc_inter_Iic_le_of_setAverage_zero
    {a b : ℝ} (hab : a ≤ b) (hcenter : (⨍ x in Set.Icc a b, x) = 0) :
    (volume (Set.Icc a b ∩ Set.Iic 0)).toReal / (volume (Set.Icc a b)).toReal ≤
      1 - Real.exp (-1) := by
  have hhalf : (1 : ℝ) / 2 ≤ 1 - Real.exp (-1) := by
    -- The bound is larger than one half because `exp 1 > 2`.
    rw [Real.exp_neg, inv_eq_one_div, le_sub_comm]
    exact (div_le_iff₀ (Real.exp_pos 1)).2 (by linarith [Real.exp_one_gt_two])
  by_cases hdeg : a = b
  · -- The singleton denominator is zero, so the totalized ratio is zero.
    subst b
    simp only [Set.Icc_self, measure_singleton, ENNReal.toReal_zero, div_zero]
    exact le_trans (by norm_num) hhalf
  have hvolReal : volume.real (Set.Icc a b) = b - a :=
    Real.volume_real_Icc_of_le hab
  have hvol : (volume (Set.Icc a b)).toReal = b - a := hvolReal
  have hInt :
      ∫ x in Set.Icc a b, x ∂volume = ∫ x in a..b, x := by
    -- Replace the set integral on `Icc` by the usual interval integral.
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  have havg : (b - a)⁻¹ * (∫ x in a..b, x) = 0 := by
    -- Expand the set average into the normalized interval integral.
    have hcenter' := hcenter
    rw [MeasureTheory.setAverage_eq, hvolReal, hInt] at hcenter'
    simpa [smul_eq_mul] using hcenter'
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hdeg)
  have hIntZero : ∫ x in a..b, x = 0 := by
    -- Clear the nonzero interval length from the normalized average.
    exact (mul_eq_zero.mp havg).resolve_left (inv_ne_zero hba)
  have hsum : a + b = 0 := by
    -- The integral formula identifies the midpoint of the interval as `0`.
    have hsq : b ^ 2 - a ^ 2 = 0 := by
      have hsq' : (b ^ 2 - a ^ 2) / 2 = 0 := by
        simpa [_root_.integral_id] using hIntZero
      linarith
    have hfac : (b - a) * (b + a) = 0 := by
      nlinarith [hsq]
    simpa [add_comm] using (mul_eq_zero.mp hfac).resolve_left hba
  have hzero : a ≤ 0 ∧ 0 ≤ b := by
    -- Once the midpoint is `0`, the interval straddles the origin.
    constructor <;> linarith
  have hInter : Set.Icc a b ∩ Set.Iic 0 = Set.Icc a 0 := by
    -- Intersecting with the nonpositive half-line just truncates the right endpoint to `0`.
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, hx.2⟩
    · intro hx
      exact ⟨⟨hx.1, le_trans hx.2 hzero.2⟩, hx.2⟩
  have hnum : (volume (Set.Icc a b ∩ Set.Iic 0)).toReal = -a := by
    -- The left-half volume is the length of `[a, 0]`.
    rw [hInter]
    exact (Real.volume_real_Icc_of_le hzero.1).trans (zero_sub a)
  calc
    (volume (Set.Icc a b ∩ Set.Iic 0)).toReal / (volume (Set.Icc a b)).toReal
        = (-a) / (b - a) := by
          rw [hnum, hvol]
    _ = (1 : ℝ) / 2 := by
      -- The centered interval contributes exactly half of its length on the left side.
      field_simp [hba]
      nlinarith [hsum]
    _ ≤ 1 - Real.exp (-1) := hhalf

/-- For a convex subset of the real line with finite positive Lebesgue volume and zero
set average of the identity, the volume fraction on the nonpositive half-line is at most
`1 - Real.exp (-1)`. The set agrees almost everywhere with its bounding closed interval. -/
theorem Convex.volumeRatio_inter_Iic_le_of_setAverage_zero
    (A : Set ℝ) (hA_convex : Convex ℝ A) (hA_finite : volume A ≠ ⊤) (hA_pos : volume A ≠ 0)
    (hA_center : (⨍ t in A, t) = 0) :
    (volume (A ∩ Set.Iic 0)).toReal / (volume A).toReal ≤ 1 - Real.exp (-1) := by
  have hA_nonempty : A.Nonempty := by
    -- Positive volume rules out the empty set.
    by_contra hA_empty
    apply hA_pos
    rw [Set.not_nonempty_iff_eq_empty.mp hA_empty, measure_empty]
  have hA_bddAbove : BddAbove A := by
    -- An unbounded-above convex subset of `ℝ` contains a whole right half-line, forcing infinite
    -- volume.
    by_contra hA_unbounded
    rcases hA_nonempty with ⟨a, ha⟩
    have hIci_subset : Set.Ici a ⊆ A := by
      intro x hx
      rcases (not_bddAbove_iff.mp hA_unbounded) x with ⟨y, hyA, hxy⟩
      exact hA_convex.ordConnected.out ha hyA ⟨hx, hxy.le⟩
    have hIci_le : volume (Set.Ici a) ≤ volume A :=
      MeasureTheory.measure_mono (μ := volume) hIci_subset
    have hA_top : volume A = ⊤ := by
      exact top_unique <| by
        simpa [Real.volume_Ici] using hIci_le
    exact hA_finite hA_top
  have hA_bddBelow : BddBelow A := by
    -- The same argument on the left gives lower boundedness.
    by_contra hA_unbounded
    rcases hA_nonempty with ⟨a, ha⟩
    have hIic_subset : Set.Iic a ⊆ A := by
      intro x hx
      rcases (not_bddBelow_iff.mp hA_unbounded) x with ⟨y, hyA, hyx⟩
      exact hA_convex.ordConnected.out hyA ha ⟨hyx.le, hx⟩
    have hIic_le : volume (Set.Iic a) ≤ volume A :=
      MeasureTheory.measure_mono (μ := volume) hIic_subset
    have hA_top : volume A = ⊤ := by
      exact top_unique <| by
        simpa [Real.volume_Iic] using hIic_le
    exact hA_finite hA_top
  have hIoo_subset :
      Set.Ioo (sInf A) (sSup A) ⊆ A :=
    (hA_convex.isConnected hA_nonempty).Ioo_csInf_csSup_subset hA_bddBelow hA_bddAbove
  have hIcc_subset : A ⊆ Set.Icc (sInf A) (sSup A) :=
    subset_Icc_csInf_csSup hA_bddBelow hA_bddAbove
  have hA_ae : A =ᵐ[volume] Set.Icc (sInf A) (sSup A) := by
    -- The open and closed bounding intervals differ only at null endpoints.
    have hEndpoints : Set.Ioo (sInf A) (sSup A) =ᵐ[volume] Set.Icc (sInf A) (sSup A) :=
      MeasureTheory.Ioo_ae_eq_Icc
    filter_upwards [hEndpoints] with x hx
    exact propext ⟨fun hxA => hIcc_subset hxA, fun hxIcc => hIoo_subset (hx.mpr hxIcc)⟩
  have hInter_ae :
      Set.inter A (Set.Iic 0) =ᵐ[volume] Set.inter (Set.Icc (sInf A) (sSup A)) (Set.Iic 0) := by
    filter_upwards [hA_ae] with x hx
    apply propext
    constructor
    · intro hx'
      exact ⟨hx.mp hx'.1, hx'.2⟩
    · intro hx'
      exact ⟨hx.mpr hx'.1, hx'.2⟩
  have hCenterInterval : (⨍ t in Set.Icc (sInf A) (sSup A), t) = 0 := by
    -- Transport the zero average to the almost-everywhere equal interval.
    rw [← MeasureTheory.setAverage_congr hA_ae]
    exact hA_center
  have hsInf_le_sSup : sInf A ≤ sSup A := by
    -- Any point of `A` lies between the infimum and the supremum.
    rcases hA_nonempty with ⟨x, hxA⟩
    exact (csInf_le hA_bddBelow hxA).trans (le_csSup hA_bddAbove hxA)
  have hIntervalRatio :
      (volume (Set.Icc (sInf A) (sSup A) ∩ Set.Iic 0)).toReal /
          (volume (Set.Icc (sInf A) (sSup A))).toReal ≤
        1 - Real.exp (-1) :=
    Real.volumeRatio_Icc_inter_Iic_le_of_setAverage_zero hsInf_le_sSup hCenterInterval
  have hNum :
      (volume (A ∩ Set.Iic 0)).toReal =
        (volume (Set.Icc (sInf A) (sSup A) ∩ Set.Iic 0)).toReal := by
    exact congrArg ENNReal.toReal (MeasureTheory.measure_congr hInter_ae)
  have hDen :
      (volume A).toReal = (volume (Set.Icc (sInf A) (sSup A))).toReal := by
    exact congrArg ENNReal.toReal (MeasureTheory.measure_congr hA_ae)
  -- Rewrite the ratio through the interval representative and close with the interval lemma.
  rw [hNum, hDen]
  exact hIntervalRatio
