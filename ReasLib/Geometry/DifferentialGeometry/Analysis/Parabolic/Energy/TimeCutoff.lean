/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.Energy
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import ReasLib.Analysis.SpecialFunctions.SmoothTransition.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic.Energy

def backwardTimeCutoff (a b t : ℝ) : ℝ :=
  1 - Real.smoothStep a b t

def backwardTimeCutoffDeriv (a b t : ℝ) : ℝ :=
  -Real.smoothPulse a b t

theorem contDiff_backwardTimeCutoff (a b : ℝ) :
    ContDiff ℝ ∞ (backwardTimeCutoff a b) :=
  contDiff_const.sub (Real.smoothStep.contDiff a b)

theorem contDiff_backwardTimeCutoffDeriv (a b : ℝ) :
    ContDiff ℝ ∞ (backwardTimeCutoffDeriv a b) :=
  (Real.smoothPulse.contDiff a b).neg

theorem hasDerivAt_backwardTimeCutoff (a b t : ℝ) :
    HasDerivAt (backwardTimeCutoff a b) (backwardTimeCutoffDeriv a b t) t := by
  simpa only [backwardTimeCutoff, backwardTimeCutoffDeriv, zero_sub] using!
    (hasDerivAt_const t 1).sub (Real.smoothStep.hasDerivAt a b t)

theorem backwardTimeCutoff_mem_Icc (a b t : ℝ) :
    backwardTimeCutoff a b t ∈ Icc (0 : ℝ) 1 := by
  have h := Real.smoothStep.mem_Icc a b t
  change 0 ≤ 1 - Real.smoothStep a b t ∧ 1 - Real.smoothStep a b t ≤ 1
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem backwardTimeCutoff_eq_one_of_le
    {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    backwardTimeCutoff a b t = 1 := by
  rw [backwardTimeCutoff, Real.smoothStep.eq_zero hab ht, sub_zero]

theorem backwardTimeCutoff_eq_zero_of_le
    {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    backwardTimeCutoff a b t = 0 := by
  rw [backwardTimeCutoff, Real.smoothStep.eq_one hab ht, sub_self]

theorem backwardTimeCutoff_eq_zero (b : ℝ) {a : ℝ} (hab : a < b) :
    backwardTimeCutoff a b b = 0 :=
  backwardTimeCutoff_eq_zero_of_le hab le_rfl

theorem backwardTimeCutoffDeriv_nonpos {a b : ℝ} (hab : a < b) (t : ℝ) :
    backwardTimeCutoffDeriv a b t ≤ 0 := by
  exact neg_nonpos.mpr (Real.smoothPulse.nonneg hab t)

theorem neg_backwardTimeCutoffDeriv_nonneg
    {a b : ℝ} (hab : a < b) (t : ℝ) :
    0 ≤ -backwardTimeCutoffDeriv a b t := by
  exact neg_nonneg.mpr (backwardTimeCutoffDeriv_nonpos hab t)

def timeCutoffDerivConstant : ℝ := 2

theorem timeCutoffDerivConstant_nonneg :
    0 ≤ timeCutoffDerivConstant :=
  by norm_num [timeCutoffDerivConstant]

theorem neg_backwardTimeCutoffDeriv_le
    {a b : ℝ} (hab : a < b) (t : ℝ) :
    -backwardTimeCutoffDeriv a b t ≤ timeCutoffDerivConstant / (b - a) := by
  simpa only [backwardTimeCutoffDeriv, timeCutoffDerivConstant, neg_neg] using Real.smoothPulse.le_two_div hab t

theorem timeCutoff_mass_error_intervalIntegral_le
    {mass error outerMass : ℝ → ℝ}
    {a t₀ t t₁ D K L : ℝ}
    (hat₀ : a < t₀) (ht₀t : t₀ ≤ t) (htt₁ : t ≤ t₁)
    (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hmass : ContinuousOn mass (Icc a t₁))
    (herror : ContinuousOn error (Icc a t₁))
    (houterMass : ContinuousOn outerMass (Icc a t₁))
    (hmass_nonneg : ∀ s ∈ Icc a t₁, 0 ≤ mass s)
    (herror_nonneg : ∀ s ∈ Icc a t₁, 0 ≤ error s)
    (houterMass_nonneg : ∀ s ∈ Icc a t₁, 0 ≤ outerMass s)
    (hmass_le : ∀ s ∈ Icc a t₁, mass s ≤ outerMass s)
    (herror_le : ∀ s ∈ Icc a t₁, error s ≤ K * outerMass s)
    (hderiv_le : ∀ s ∈ Icc a t₁, Real.smoothPulse a t₀ s ≤ D)
    (houterMass_le : (∫ s in a..t₁, outerMass s) ≤ L) :
    (∫ s in a..t,
      Real.smoothPulse a t₀ s * mass s +
        Real.smoothStep a t₀ s * (4 * error s)) ≤
      (D + 4 * K) * L := by
  have hat : a ≤ t := hat₀.le.trans ht₀t
  have hat₁ : a ≤ t₁ := hat.trans htt₁
  let lhs : ℝ → ℝ := fun s =>
    Real.smoothPulse a t₀ s * mass s + Real.smoothStep a t₀ s * (4 * error s)
  let rhs : ℝ → ℝ := fun s => (D + 4 * K) * outerMass s
  have hlhs_cont : ContinuousOn lhs (Icc a t) := by
    have hsubset : Icc a t ⊆ Icc a t₁ := fun s hs => ⟨hs.1, hs.2.trans htt₁⟩
    exact ((Real.smoothPulse.contDiff a t₀).continuous.continuousOn.mul
      (hmass.mono hsubset)).add
        ((Real.smoothStep.contDiff a t₀).continuous.continuousOn.mul
          (continuousOn_const.mul (herror.mono hsubset)))
  have hrhs_cont : ContinuousOn rhs (Icc a t) := by
    exact continuousOn_const.mul
      (houterMass.mono (fun s hs => ⟨hs.1, hs.2.trans htt₁⟩))
  have hlhs_int : IntervalIntegrable lhs volume a t := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hat] using hlhs_cont
  have hrhs_int : IntervalIntegrable rhs volume a t := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hat] using hrhs_cont
  have hpoint : ∀ s ∈ Icc a t, lhs s ≤ rhs s := by
    intro s hs
    have hs' : s ∈ Icc a t₁ := ⟨hs.1, hs.2.trans htt₁⟩
    have htime := Real.smoothStep.mem_Icc a t₀ s
    have htime_term :
        Real.smoothPulse a t₀ s * mass s ≤ D * outerMass s := by
      calc
        Real.smoothPulse a t₀ s * mass s ≤ D * mass s :=
          mul_le_mul_of_nonneg_right (hderiv_le s hs') (hmass_nonneg s hs')
        _ ≤ D * outerMass s := mul_le_mul_of_nonneg_left (hmass_le s hs') hD
    have herror_term :
        Real.smoothStep a t₀ s * (4 * error s) ≤ 4 * K * outerMass s := by
      calc
        Real.smoothStep a t₀ s * (4 * error s) ≤ 1 * (4 * error s) :=
          mul_le_mul_of_nonneg_right htime.2
            (mul_nonneg (by norm_num) (herror_nonneg s hs'))
        _ = 4 * error s := one_mul _
        _ ≤ 4 * (K * outerMass s) :=
          mul_le_mul_of_nonneg_left (herror_le s hs') (by norm_num)
        _ = 4 * K * outerMass s := by ring
    dsimp only [lhs, rhs]
    linarith
  have hmono : (∫ s in a..t, lhs s) ≤ ∫ s in a..t, rhs s :=
    intervalIntegral.integral_mono_on hat hlhs_int hrhs_int hpoint
  have houter_int : IntervalIntegrable outerMass volume a t₁ := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hat₁] using houterMass
  have houter_mono : (∫ s in a..t, outerMass s) ≤ ∫ s in a..t₁, outerMass s := by
    exact intervalIntegral.integral_mono_interval le_rfl hat htt₁
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact houterMass_nonneg s ⟨hs.1.le, hs.2⟩)
      houter_int
  have hcoefficient : 0 ≤ D + 4 * K := add_nonneg hD (mul_nonneg (by norm_num) hK)
  calc
    (∫ s in a..t, Real.smoothPulse a t₀ s * mass s +
        Real.smoothStep a t₀ s * (4 * error s)) = ∫ s in a..t, lhs s := rfl
    _ ≤ ∫ s in a..t, rhs s := hmono
    _ = (D + 4 * K) * ∫ s in a..t, outerMass s := by
      simp only [rhs, intervalIntegral.integral_const_mul]
    _ ≤ (D + 4 * K) * ∫ s in a..t₁, outerMass s :=
      mul_le_mul_of_nonneg_left houter_mono hcoefficient
    _ ≤ (D + 4 * K) * L :=
      mul_le_mul_of_nonneg_left houterMass_le hcoefficient

theorem backwardTimeCutoff_mass_error_intervalIntegral_le
    {mass error outerMass : ℝ → ℝ}
    {a t t₁ b C D K L : ℝ}
    (hat : a ≤ t) (htt₁ : t ≤ t₁) (ht₁b : t₁ < b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hmass : ContinuousOn mass (Icc a b))
    (herror : ContinuousOn error (Icc a b))
    (houterMass : ContinuousOn outerMass (Icc a b))
    (hmass_nonneg : ∀ s ∈ Icc a b, 0 ≤ mass s)
    (herror_nonneg : ∀ s ∈ Icc a b, 0 ≤ error s)
    (houterMass_nonneg : ∀ s ∈ Icc a b, 0 ≤ outerMass s)
    (hmass_le : ∀ s ∈ Icc a b, mass s ≤ outerMass s)
    (herror_le : ∀ s ∈ Icc a b, error s ≤ K * outerMass s)
    (hderiv_le : ∀ s ∈ Icc a b, -backwardTimeCutoffDeriv t₁ b s ≤ D)
    (houterMass_le : (∫ s in a..b, outerMass s) ≤ L) :
    (∫ s in t..b,
      (-backwardTimeCutoffDeriv t₁ b s) * mass s +
        backwardTimeCutoff t₁ b s * (C * error s)) ≤
      (D + C * K) * L := by
  have htb : t ≤ b := htt₁.trans ht₁b.le
  let lhs : ℝ → ℝ := fun s =>
    (-backwardTimeCutoffDeriv t₁ b s) * mass s +
      backwardTimeCutoff t₁ b s * (C * error s)
  let rhs : ℝ → ℝ := fun s => (D + C * K) * outerMass s
  have hsubset : Icc t b ⊆ Icc a b := fun s hs => ⟨hat.trans hs.1, hs.2⟩
  have hlhs_cont : ContinuousOn lhs (Icc t b) := by
    exact ((contDiff_backwardTimeCutoffDeriv t₁ b).neg.continuous.continuousOn.mul
      (hmass.mono hsubset)).add
        ((contDiff_backwardTimeCutoff t₁ b).continuous.continuousOn.mul
          (continuousOn_const.mul (herror.mono hsubset)))
  have hrhs_cont : ContinuousOn rhs (Icc t b) :=
    continuousOn_const.mul (houterMass.mono hsubset)
  have hlhs_int : IntervalIntegrable lhs volume t b := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le htb] using hlhs_cont
  have hrhs_int : IntervalIntegrable rhs volume t b := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le htb] using hrhs_cont
  have hpoint : ∀ s ∈ Icc t b, lhs s ≤ rhs s := by
    intro s hs
    have hs' := hsubset hs
    have htime := backwardTimeCutoff_mem_Icc t₁ b s
    have htime_term :
        (-backwardTimeCutoffDeriv t₁ b s) * mass s ≤ D * outerMass s := by
      calc
        _ ≤ D * mass s :=
          mul_le_mul_of_nonneg_right (hderiv_le s hs') (hmass_nonneg s hs')
        _ ≤ D * outerMass s :=
          mul_le_mul_of_nonneg_left (hmass_le s hs') hD
    have herror_term :
        backwardTimeCutoff t₁ b s * (C * error s) ≤
          C * K * outerMass s := by
      calc
        _ ≤ 1 * (C * error s) :=
          mul_le_mul_of_nonneg_right htime.2
            (mul_nonneg hC (herror_nonneg s hs'))
        _ = C * error s := one_mul _
        _ ≤ C * (K * outerMass s) :=
          mul_le_mul_of_nonneg_left (herror_le s hs') hC
        _ = C * K * outerMass s := by ring
    dsimp only [lhs, rhs]
    linarith
  have hmono : (∫ s in t..b, lhs s) ≤ ∫ s in t..b, rhs s :=
    intervalIntegral.integral_mono_on htb hlhs_int hrhs_int hpoint
  have houter_int : IntervalIntegrable outerMass volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le (hat.trans htb)] using houterMass
  have houter_mono : (∫ s in t..b, outerMass s) ≤ ∫ s in a..b, outerMass s := by
    exact intervalIntegral.integral_mono_interval hat htb le_rfl
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact houterMass_nonneg s ⟨hs.1.le, hs.2⟩)
      houter_int
  have hcoefficient : 0 ≤ D + C * K :=
    add_nonneg hD (mul_nonneg hC hK)
  calc
    (∫ s in t..b,
      (-backwardTimeCutoffDeriv t₁ b s) * mass s +
        backwardTimeCutoff t₁ b s * (C * error s)) =
        ∫ s in t..b, lhs s := rfl
    _ ≤ ∫ s in t..b, rhs s := hmono
    _ = (D + C * K) * ∫ s in t..b, outerMass s := by
      simp only [rhs, intervalIntegral.integral_const_mul]
    _ ≤ (D + C * K) * ∫ s in a..b, outerMass s :=
      mul_le_mul_of_nonneg_left houter_mono hcoefficient
    _ ≤ (D + C * K) * L :=
      mul_le_mul_of_nonneg_left houterMass_le hcoefficient

theorem weight_mul_sub_eq_intervalIntegral
    {weight dweight energy denergy : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hdweight : ContinuousOn dweight (Icc a b))
    (hweight : ∀ t ∈ Icc a b, HasDerivAt weight (dweight t) t)
    (hdenergy : ContinuousOn denergy (Icc a b))
    (henergy : ∀ t ∈ Icc a b, HasDerivAt energy (denergy t) t) :
    weight b * energy b - weight a * energy a =
      ∫ t in a..b, dweight t * energy t + weight t * denergy t := by
  have hw : ContinuousOn weight (Icc a b) :=
    fun t ht => (hweight t ht).continuousAt.continuousWithinAt
  have he : ContinuousOn energy (Icc a b) :=
    fun t ht => (henergy t ht).continuousAt.continuousWithinAt
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hw.mul he)
    (fun t ht => (hweight t (Ioo_subset_Icc_self ht)).mul (henergy t (Ioo_subset_Icc_self ht)))
    (((hdweight.mul he).add (hw.mul hdenergy)).intervalIntegrable_of_Icc hab)

theorem weight_mul_energy_inequality
    {weight dweight energy denergy dissipation source : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hdweight : ContinuousOn dweight (Icc a b))
    (hweight : ∀ t ∈ Icc a b, HasDerivAt weight (dweight t) t)
    (hdenergy : ContinuousOn denergy (Icc a b))
    (henergyDeriv : ∀ t ∈ Icc a b, HasDerivAt energy (denergy t) t)
    (hdissipation : ContinuousOn dissipation (Icc a b))
    (hsource : ContinuousOn source (Icc a b))
    (henergy : ∀ t ∈ Icc a b,
      dweight t * energy t + weight t * denergy t + dissipation t ≤ source t) :
    weight b * energy b - weight a * energy a +
        ∫ t in a..b, dissipation t ≤ ∫ t in a..b, source t := by
  have hidentity := weight_mul_sub_eq_intervalIntegral
    hab hdweight hweight hdenergy henergyDeriv
  have hweight_cont : ContinuousOn weight (Icc a b) :=
    fun t ht => (hweight t ht).continuousAt.continuousWithinAt
  have henergy_cont : ContinuousOn energy (Icc a b) :=
    fun t ht => (henergyDeriv t ht).continuousAt.continuousWithinAt
  have hderivative : ContinuousOn
      (fun t => dweight t * energy t + weight t * denergy t) (Icc a b) :=
    (hdweight.mul henergy_cont).add (hweight_cont.mul hdenergy)
  rw [hidentity, ← intervalIntegral.integral_add
    (hderivative.intervalIntegrable_of_Icc hab) (hdissipation.intervalIntegrable_of_Icc hab)]
  exact intervalIntegral.integral_mono_on hab
    ((hderivative.add hdissipation).intervalIntegrable_of_Icc hab)
    (hsource.intervalIntegrable_of_Icc hab) henergy

theorem intervalIntegral_le_const_mul_sup_rpow
    {lhs mass energy : ℝ → ℝ} {C S theta a b : ℝ}
    (hab : a ≤ b)
    (hlhs : ContinuousOn lhs (Icc a b))
    (henergy : ContinuousOn energy (Icc a b))
    (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hmass_nonneg : ∀ t ∈ Icc a b, 0 ≤ mass t)
    (hmass_le : ∀ t ∈ Icc a b, mass t ≤ S)
    (henergy_nonneg : ∀ t ∈ Icc a b, 0 ≤ energy t)
    (hpoint : ∀ t ∈ Icc a b,
      lhs t ≤ C * mass t ^ theta * energy t) :
    ∫ t in a..b, lhs t ≤
      C * S ^ theta * ∫ t in a..b, energy t := by
  have hlhs_int : IntervalIntegrable lhs volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hab] using hlhs
  have hright_cont : ContinuousOn
      (fun t => (C * S ^ theta) * energy t) (Icc a b) :=
    continuousOn_const.mul henergy
  have hright_int : IntervalIntegrable
      (fun t => (C * S ^ theta) * energy t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hab] using hright_cont
  have hmono : ∀ t ∈ Icc a b,
      lhs t ≤ (C * S ^ theta) * energy t := by
    intro t ht
    refine (hpoint t ht).trans ?_
    have hrpow : mass t ^ theta ≤ S ^ theta :=
      Real.rpow_le_rpow (hmass_nonneg t ht) (hmass_le t ht) htheta
    calc
      C * mass t ^ theta * energy t ≤
          C * S ^ theta * energy t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow hC) (henergy_nonneg t ht)
      _ = (C * S ^ theta) * energy t := rfl
  have hint := intervalIntegral.integral_mono_on hab hlhs_int hright_int hmono
  simpa only [intervalIntegral.integral_const_mul] using hint

theorem inner_mass_and_dissipation_le
    {weight mass dissipation source : ℝ → ℝ}
    {a t₀ t₁ A : ℝ}
    (hat₀ : a ≤ t₀) (ht₀t₁ : t₀ ≤ t₁)
    (hweight : ContinuousOn weight (Icc a t₁))
    (hdissipation : ContinuousOn dissipation (Icc a t₁))
    (hweight_nonneg : ∀ t ∈ Icc a t₁, 0 ≤ weight t)
    (hdissipation_nonneg : ∀ t ∈ Icc a t₁, 0 ≤ dissipation t)
    (hweight_a : weight a = 0)
    (hweight_inner : ∀ t ∈ Icc t₀ t₁, weight t = 1)
    (hmass_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ mass t)
    (hsource_le : ∀ t ∈ Icc t₀ t₁, ∫ s in a..t, source s ≤ A)
    (hweighted : ∀ t ∈ Icc t₀ t₁,
      weight t * mass t - weight a * mass a +
          ∫ s in a..t, weight s * dissipation s ≤
        ∫ s in a..t, source s) :
    (∀ t ∈ Icc t₀ t₁, mass t ≤ A) ∧
      (∫ t in t₀..t₁, dissipation t) ≤ A := by
  have hat₁ : a ≤ t₁ := hat₀.trans ht₀t₁
  have hweighted_cont : ContinuousOn
      (fun t => weight t * dissipation t) (Icc a t₁) :=
    hweight.mul hdissipation
  have hmass_le : ∀ t ∈ Icc t₀ t₁, mass t ≤ A := by
    intro t ht
    have hat : a ≤ t := hat₀.trans ht.1
    have hinterval_nonneg : 0 ≤ ∫ s in a..t, weight s * dissipation s :=
      intervalIntegral.integral_nonneg hat (fun s hs =>
        mul_nonneg
          (hweight_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
          (hdissipation_nonneg s ⟨hs.1, hs.2.trans ht.2⟩))
    have h := (hweighted t ht).trans (hsource_le t ht)
    rw [hweight_inner t ht, hweight_a] at h
    simpa only [one_mul, zero_mul, zero_add] using h.trans' (by linarith)
  refine ⟨hmass_le, ?_⟩
  have hleft_cont : ContinuousOn
      (fun t => weight t * dissipation t) (Icc a t₀) :=
    hweighted_cont.mono (fun t ht => ⟨ht.1, ht.2.trans ht₀t₁⟩)
  have hinner_cont : ContinuousOn
      (fun t => weight t * dissipation t) (Icc t₀ t₁) :=
    hweighted_cont.mono (fun t ht => ⟨hat₀.trans ht.1, ht.2⟩)
  have hleft_int : IntervalIntegrable
      (fun t => weight t * dissipation t) volume a t₀ := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hat₀] using hleft_cont
  have hinner_int : IntervalIntegrable
      (fun t => weight t * dissipation t) volume t₀ t₁ := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le ht₀t₁] using hinner_cont
  have hleft_nonneg : 0 ≤ ∫ t in a..t₀, weight t * dissipation t :=
    intervalIntegral.integral_nonneg hat₀ (fun t ht =>
      mul_nonneg
        (hweight_nonneg t ⟨ht.1, ht.2.trans ht₀t₁⟩)
        (hdissipation_nonneg t ⟨ht.1, ht.2.trans ht₀t₁⟩))
  have hinner_eq :
      (∫ t in t₀..t₁, weight t * dissipation t) =
        ∫ t in t₀..t₁, dissipation t := by
    apply intervalIntegral.integral_congr
    intro t ht
    change weight t * dissipation t = dissipation t
    rw [hweight_inner t (by simpa [uIcc_of_le ht₀t₁] using ht), one_mul]
  have htotal := (hweighted t₁ ⟨ht₀t₁, le_rfl⟩).trans
    (hsource_le t₁ ⟨ht₀t₁, le_rfl⟩)
  rw [hweight_inner t₁ ⟨ht₀t₁, le_rfl⟩, hweight_a] at htotal
  simp only [one_mul, zero_mul, sub_zero] at htotal
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hinner_int,
    hinner_eq] at htotal
  linarith [hmass_nonneg t₁ ⟨ht₀t₁, le_rfl⟩]

theorem backward_inner_mass_and_dissipation_le
    {weight mass dissipation source : ℝ → ℝ}
    {a t₁ b A : ℝ}
    (hat₁ : a ≤ t₁) (ht₁b : t₁ ≤ b)
    (hweight : ContinuousOn weight (Icc a b))
    (hdissipation : ContinuousOn dissipation (Icc a b))
    (hweight_nonneg : ∀ t ∈ Icc a b, 0 ≤ weight t)
    (hdissipation_nonneg : ∀ t ∈ Icc a b, 0 ≤ dissipation t)
    (hweight_b : weight b = 0)
    (hweight_inner : ∀ t ∈ Icc a t₁, weight t = 1)
    (hmass_nonneg : ∀ t ∈ Icc a t₁, 0 ≤ mass t)
    (hsource_le : ∀ t ∈ Icc a t₁, ∫ s in t..b, source s ≤ A)
    (hweighted : ∀ t ∈ Icc a t₁,
      weight t * mass t - weight b * mass b +
          ∫ s in t..b, weight s * dissipation s ≤
        ∫ s in t..b, source s) :
    (∀ t ∈ Icc a t₁, mass t ≤ A) ∧
      (∫ t in a..t₁, dissipation t) ≤ A := by
  have hab : a ≤ b := hat₁.trans ht₁b
  have hweighted_cont : ContinuousOn
      (fun t => weight t * dissipation t) (Icc a b) :=
    hweight.mul hdissipation
  have hmass_le : ∀ t ∈ Icc a t₁, mass t ≤ A := by
    intro t ht
    have htb : t ≤ b := ht.2.trans ht₁b
    have hinterval_nonneg : 0 ≤ ∫ s in t..b, weight s * dissipation s :=
      intervalIntegral.integral_nonneg htb (fun s hs =>
        mul_nonneg
          (hweight_nonneg s ⟨ht.1.trans hs.1, hs.2⟩)
          (hdissipation_nonneg s ⟨ht.1.trans hs.1, hs.2⟩))
    have h := (hweighted t ht).trans (hsource_le t ht)
    rw [hweight_inner t ht, hweight_b] at h
    simp only [one_mul, zero_mul, sub_zero] at h
    linarith
  refine ⟨hmass_le, ?_⟩
  have hinner_cont : ContinuousOn
      (fun t => weight t * dissipation t) (Icc a t₁) :=
    hweighted_cont.mono (fun t ht => ⟨ht.1, ht.2.trans ht₁b⟩)
  have hright_cont : ContinuousOn
      (fun t => weight t * dissipation t) (Icc t₁ b) :=
    hweighted_cont.mono (fun t ht => ⟨hat₁.trans ht.1, ht.2⟩)
  have hinner_int : IntervalIntegrable
      (fun t => weight t * dissipation t) volume a t₁ := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hat₁] using hinner_cont
  have hright_int : IntervalIntegrable
      (fun t => weight t * dissipation t) volume t₁ b := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le ht₁b] using hright_cont
  have hright_nonneg : 0 ≤ ∫ t in t₁..b, weight t * dissipation t :=
    intervalIntegral.integral_nonneg ht₁b (fun t ht =>
      mul_nonneg
        (hweight_nonneg t ⟨hat₁.trans ht.1, ht.2⟩)
        (hdissipation_nonneg t ⟨hat₁.trans ht.1, ht.2⟩))
  have hinner_eq :
      (∫ t in a..t₁, weight t * dissipation t) =
        ∫ t in a..t₁, dissipation t := by
    apply intervalIntegral.integral_congr
    intro t ht
    change weight t * dissipation t = dissipation t
    rw [hweight_inner t (by simpa [uIcc_of_le hat₁] using ht), one_mul]
  have htotal := (hweighted a ⟨le_rfl, hat₁⟩).trans
    (hsource_le a ⟨le_rfl, hat₁⟩)
  rw [hweight_inner a ⟨le_rfl, hat₁⟩, hweight_b] at htotal
  simp only [one_mul, zero_mul, sub_zero] at htotal
  rw [← intervalIntegral.integral_add_adjacent_intervals hinner_int hright_int,
    hinner_eq] at htotal
  linarith [hmass_nonneg a ⟨le_rfl, hat₁⟩]

theorem norm_sq_sub_eq_intervalIntegral_inner_deriv
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {u du : ℝ → X} {a b : ℝ}
    (hab : a ≤ b)
    (hdu : ContinuousOn du (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (du t) t) :
    ‖u b‖ ^ 2 - ‖u a‖ ^ 2 =
      ∫ t in a..b, 2 * inner ℝ (u t) (du t) := by
  exact (intervalIntegral.integral_two_mul_inner_deriv hab hdu hu).symm

theorem weight_mul_norm_sq_sub_eq_intervalIntegral
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {weight dweight : ℝ → ℝ} {u du : ℝ → X} {a b : ℝ}
    (hab : a ≤ b)
    (hdweight : ContinuousOn dweight (Icc a b))
    (hweight : ∀ t ∈ Icc a b, HasDerivAt weight (dweight t) t)
    (hdu : ContinuousOn du (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (du t) t) :
    weight b * ‖u b‖ ^ 2 - weight a * ‖u a‖ ^ 2 =
      ∫ t in a..b,
        dweight t * ‖u t‖ ^ 2 + weight t * (2 * inner ℝ (u t) (du t)) := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  exact weight_mul_sub_eq_intervalIntegral (energy := fun t => ‖u t‖ ^ 2)
    (denergy := fun t => 2 * inner ℝ (u t) (du t)) hab hdweight hweight
    (continuousOn_const.mul (hc.inner hdu)) (fun t ht => (hu t ht).norm_sq)

theorem weight_mul_norm_sq_energy_inequality
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {weight dweight : ℝ → ℝ} {u du : ℝ → X}
    {dissipation source : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hdweight : ContinuousOn dweight (Icc a b))
    (hweight : ∀ t ∈ Icc a b, HasDerivAt weight (dweight t) t)
    (hdu : ContinuousOn du (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (du t) t)
    (hdissipation : ContinuousOn dissipation (Icc a b))
    (hsource : ContinuousOn source (Icc a b))
    (henergy : ∀ t ∈ Icc a b,
      dweight t * ‖u t‖ ^ 2 + weight t * (2 * inner ℝ (u t) (du t)) +
        dissipation t ≤ source t) :
    weight b * ‖u b‖ ^ 2 - weight a * ‖u a‖ ^ 2 +
        ∫ t in a..b, dissipation t ≤ ∫ t in a..b, source t := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  exact weight_mul_energy_inequality (energy := fun t => ‖u t‖ ^ 2)
    (denergy := fun t => 2 * inner ℝ (u t) (du t)) hab hdweight hweight
    (continuousOn_const.mul (hc.inner hdu)) (fun t ht => (hu t ht).norm_sq)
    hdissipation hsource henergy

section

open scoped ENNReal NNReal

theorem exists_smooth_timeCutoff_eq_one_on_Icc {a b T : ℝ}
    (ha : 0 < a) (hb : b < T) :
    ∃ (ζ : ℝ → ℝ) (K : ℝ≥0),
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      (∀ t, 0 ≤ ζ t) ∧ (∀ t, ζ t ≤ 1) ∧ LipschitzWith K ζ ∧
      ζ 0 = 0 ∧ ζ T = 0 ∧ ∀ t ∈ Icc a b, ζ t = 1 := by
  have hζ := Real.smoothWindow.contDiff 0 a b T
  have hs := Real.smoothWindow.hasCompactSupport ha hb
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hζ (by simp)
  exact ⟨_, K, hζ, hs, fun t => (Real.smoothWindow.mem_Icc 0 a b T t).1,
    fun t => (Real.smoothWindow.mem_Icc 0 a b T t).2, hK,
    Real.smoothWindow.eq_zero_of_le ha le_rfl, Real.smoothWindow.eq_zero_of_ge hb le_rfl,
    fun _ => Real.smoothWindow.eq_one ha hb⟩

theorem integral_Icc_le_integral_mul_cutoff {a b : ℝ} {μ : Measure ℝ}
    {E ζ : ℝ → ℝ} (hE : Integrable E μ) (hEpos : ∀ t, 0 ≤ E t)
    (hζ : MemLp ζ ∞ μ) (hζpos : ∀ t, 0 ≤ ζ t)
    (hζone : ∀ t ∈ Icc a b, ζ t = 1) :
    (∫ t in Icc a b, E t ∂μ) ≤ ∫ t, ζ t * E t ∂μ := by
  have hI : Integrable (fun t => ζ t * E t) μ :=
    (hE.mul_of_top_right hζ).congr (Filter.Eventually.of_forall fun _ => rfl)
  calc
    _ = ∫ t in Icc a b, ζ t * E t ∂μ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change E t = ζ t * E t
      rw [hζone t ht, one_mul]
    _ ≤ _ := setIntegral_le_integral hI
      (Filter.Eventually.of_forall fun t => mul_nonneg (hζpos t) (hEpos t))

end

end DifferentialGeometry.Analysis.Parabolic.Energy
