/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.SpecialFunctions.SmoothTransitionBounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth approximations to absolute value and the positive part

The transition has width twice the smoothing radius. Shifting before taking
the average with the identity fixes the entire nonpositive half-line and
gives a derivative that vanishes there, including at the origin.
-/

@[expose] public section

open scoped ContDiff

namespace Real

noncomputable def smoothAbs (ε x : ℝ) : ℝ :=
  x + 2 * ∫ t in x..ε, smoothTransition ((ε - t) / (2 * ε))

namespace smoothAbs

private theorem contDiff_integrand (ε : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => smoothTransition ((ε - t) / (2 * ε))) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (2 * ε))

theorem hasDerivAt (ε x : ℝ) :
    HasDerivAt (smoothAbs ε) (1 - 2 * smoothTransition ((ε - x) / (2 * ε))) x := by
  have hc := (contDiff_integrand ε).continuous
  have hi := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x ε)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert! (hasDerivAt_id x).add (hi.const_mul 2) using 1
  ring

theorem deriv (ε x : ℝ) :
    _root_.deriv (smoothAbs ε) x = 1 - 2 * smoothTransition ((ε - x) / (2 * ε)) :=
  (hasDerivAt ε x).deriv

theorem contDiff (ε : ℝ) : ContDiff ℝ ∞ (smoothAbs ε) := by
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun x => (hasDerivAt ε x).differentiableAt, ?_⟩
  have h : _root_.deriv (smoothAbs ε) =
      fun x => 1 - 2 * smoothTransition ((ε - x) / (2 * ε)) := funext (deriv ε)
  rw [h]
  exact contDiff_const.sub (contDiff_const.mul (contDiff_integrand ε))

theorem deriv_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    _root_.deriv (smoothAbs ε) x = 0 ↔ x = 0 := by
  rw [deriv]
  constructor
  · intro h
    have hhalf : smoothTransition ((ε - x) / (2 * ε)) = (2 : ℝ)⁻¹ := by linarith
    have heq := smoothTransition.eq_half_iff.mp hhalf
    field_simp [hε] at heq
    linarith
  · rintro rfl
    have heq : (ε - 0) / (2 * ε) = (2 : ℝ)⁻¹ := by field_simp [hε]; ring
    rw [heq, smoothTransition.half]
    norm_num

theorem abs_deriv_le_one (ε x : ℝ) : |_root_.deriv (smoothAbs ε) x| ≤ 1 := by
  rw [deriv, abs_le]
  constructor <;> linarith [smoothTransition.nonneg ((ε - x) / (2 * ε)),
    smoothTransition.le_one ((ε - x) / (2 * ε))]

theorem lipschitzWith (ε : ℝ) : LipschitzWith 1 (smoothAbs ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((contDiff ε).differentiable (by simp))
  intro x
  exact NNReal.coe_le_coe.mp (by simpa using abs_deriv_le_one ε x)

theorem hasDerivAt_deriv_zero {ε : ℝ} (hε : ε ≠ 0) :
    HasDerivAt (_root_.deriv (smoothAbs ε)) (2 / ε) 0 := by
  have ha : HasDerivAt (fun x : ℝ => (ε - x) / (2 * ε)) (-1 / (2 * ε)) 0 :=
    ((hasDerivAt_id 0).const_sub ε).div_const (2 * ε)
  have heq : (ε - 0) / (2 * ε) = (2 : ℝ)⁻¹ := by field_simp [hε]; ring
  have hh : HasDerivAt smoothTransition 2 ((ε - 0) / (2 * ε)) := by
    rw [heq]
    exact smoothTransition.hasDerivAt_half
  have hd := ((hh.comp 0 ha).const_mul 2).const_sub 1
  convert! hd using 1
  · funext x
    exact deriv ε x
  · field_simp

theorem deriv_deriv_zero {ε : ℝ} (hε : ε ≠ 0) :
    _root_.deriv (_root_.deriv (smoothAbs ε)) 0 = 2 / ε :=
  (hasDerivAt_deriv_zero hε).deriv

theorem convexOn {ε : ℝ} (hε : 0 < ε) : ConvexOn ℝ Set.univ (smoothAbs ε) := by
  apply Monotone.convexOn_univ_of_deriv ((contDiff ε).differentiable (by simp))
  intro x y hxy
  rw [deriv, deriv]
  have h := smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left hxy ε) (by positivity : 0 ≤ 2 * ε))
  linarith

private theorem eq_self_of_le_aux {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) :
    smoothAbs ε x = x := by
  have hi : (∫ t in x..ε, smoothTransition ((ε - t) / (2 * ε))) = 0 := by
    calc
      _ = ∫ _ in x..ε, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_ge hx] at ht
        exact smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (by positivity))
      _ = 0 := by simp
  simp [smoothAbs, hi]

theorem neg {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) : smoothAbs ε (-x) = smoothAbs ε x := by
  have hd (y : ℝ) : HasDerivAt (fun z => smoothAbs ε (-z) - smoothAbs ε z) 0 y := by
    have harg : (ε - -y) / (2 * ε) = 1 - (ε - y) / (2 * ε) := by
      field_simp [hε]
      ring
    convert! ((hasDerivAt ε (-y)).comp y (hasDerivAt_neg y)).sub (hasDerivAt ε y) using 1
    rw [harg, smoothTransition.one_sub]
    ring
  have h := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) x 0
  have hz : smoothAbs ε (-x) - smoothAbs ε x = 0 := by simpa using h
  exact sub_eq_zero.mp hz

theorem eq_abs_of_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) : smoothAbs ε x = |x| := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    exact eq_self_of_le_aux hε hx
  · rw [abs_of_neg hx0] at hx ⊢
    rw [← neg hε.ne' x]
    exact eq_self_of_le_aux hε hx

theorem eq_self_of_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : smoothAbs ε x = x :=
  (eq_abs_of_le hε (hx.trans (le_abs_self x))).trans (abs_of_nonneg (hε.le.trans hx))

theorem eq_neg_of_le {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ -ε) : smoothAbs ε x = -x := by
  have hx0 : x ≤ 0 := by linarith
  rw [eq_abs_of_le hε (by rw [abs_of_nonpos hx0]; linarith), abs_of_nonpos hx0]

theorem abs {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) : smoothAbs ε |x| = smoothAbs ε x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, neg hε]

theorem sub_abs_mem_Icc {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothAbs ε x - |x| ∈ Set.Icc 0 (2 * ε) := by
  by_cases hx : ε ≤ |x|
  · rw [eq_abs_of_le hε hx, sub_self]
    exact ⟨le_rfl, by positivity⟩
  · have hxε : |x| ≤ ε := (not_le.mp hx).le
    have hl := (lipschitzWith ε).dist_le_mul |x| ε
    rw [abs hε.ne', eq_self_of_le hε le_rfl] at hl
    have hb : |smoothAbs ε x - ε| ≤ ε - |x| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul,
        abs_of_nonpos (sub_nonpos.mpr hxε), neg_sub] using hl
    have h := abs_le.mp hb
    constructor <;> linarith [abs_nonneg x]

theorem mul_left (a ε x : ℝ) : smoothAbs (a * ε) (a * x) = a * smoothAbs ε x := by
  by_cases ha : a = 0
  · subst a
    simp [smoothAbs]
  have harg (t : ℝ) : (a * ε - a * t) / (2 * (a * ε)) = (ε - t) / (2 * ε) := by
    rw [← mul_sub, show 2 * (a * ε) = a * (2 * ε) by ring,
      mul_div_mul_left _ _ ha]
  have hi := intervalIntegral.smul_integral_comp_mul_left
    (a := x) (b := ε) (fun t : ℝ => smoothTransition ((a * ε - t) / (2 * (a * ε)))) a
  simp only [harg, smul_eq_mul] at hi
  unfold smoothAbs
  rw [← hi]
  ring

theorem div (ε x a : ℝ) : smoothAbs (ε / a) (x / a) = smoothAbs ε x / a := by
  simpa only [div_eq_mul_inv, mul_comm] using smoothAbs.mul_left a⁻¹ ε x

theorem deriv_pos {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    0 < _root_.deriv (smoothAbs ε) x := by
  have hy : (ε - x) / (2 * ε) < (2 : ℝ)⁻¹ :=
    (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mpr (by linarith)
  have h := (smoothTransition.lt_iff_lt_of_mem_Ioo_right
    (by norm_num : (2 : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1)).mpr hy
  rw [smoothTransition.half] at h
  rw [deriv]
  linarith

theorem strictMonoOn_Ici {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (smoothAbs ε) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiff ε).continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  exact deriv_pos hε hx

theorem image_Ici {ε : ℝ} (hε : 0 < ε) :
    smoothAbs ε '' Set.Ici 0 = Set.Ici (smoothAbs ε 0) := by
  apply (contDiff ε).continuous.continuousOn.image_Ici_of_monotoneOn (strictMonoOn_Ici hε).monotoneOn
  apply Filter.tendsto_id.congr'
  filter_upwards [Filter.eventually_ge_atTop ε] with x hx
  exact (eq_self_of_le hε hx).symm

theorem pos_zero {ε : ℝ} (hε : 0 < ε) : 0 < smoothAbs ε 0 := by
  have hi : 0 < ∫ t : ℝ in 0..ε, smoothTransition ((ε - t) / (2 * ε)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((contDiff_integrand ε).continuous.intervalIntegrable 0 ε) ?_ hε
    intro t ht
    exact smoothTransition.pos_of_pos (div_pos (sub_pos.mpr ht.2) (by positivity))
  unfold smoothAbs
  linarith

theorem apply_zero_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) : smoothAbs ε 0 ≤ smoothAbs ε x := by
  have h := (strictMonoOn_Ici hε).monotoneOn (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show |x| ∈ Set.Ici 0 from abs_nonneg x) (abs_nonneg x)
  rwa [abs hε.ne'] at h

theorem pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < smoothAbs ε x :=
  (pos_zero hε).trans_le (apply_zero_le hε x)

end smoothAbs

/-- A smooth positive part, zero on the nonpositive half-line. -/
noncomputable def smoothPositivePart (ε x : ℝ) : ℝ :=
  (smoothAbs ε (x - ε) + (x - ε)) / 2

namespace smoothPositivePart

theorem contDiff (ε : ℝ) : ContDiff ℝ ∞ (smoothPositivePart ε) :=
  (((smoothAbs.contDiff ε).comp (contDiff_id.sub contDiff_const)).add
    (contDiff_id.sub contDiff_const)).div_const _

theorem zero_of_nonpos {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ 0) :
    smoothPositivePart ε x = 0 := by
  rw [smoothPositivePart, smoothAbs.eq_neg_of_le hε (by linarith)]
  ring

theorem eq_sub_of_two_mul_le {ε x : ℝ} (hε : 0 < ε) (hx : 2 * ε ≤ x) :
    smoothPositivePart ε x = x - ε := by
  rw [smoothPositivePart, smoothAbs.eq_self_of_le hε (by linarith)]
  ring

theorem hasDerivAt (ε x : ℝ) :
    HasDerivAt (smoothPositivePart ε) (1 - smoothTransition ((ε - (x - ε)) / (2 * ε))) x := by
  have h := (hasDerivAt_id x).sub_const ε
  refine ((((smoothAbs.hasDerivAt ε (x - ε)).comp x h).add h).div_const 2).congr_deriv ?_
  ring

theorem deriv_mem_Icc (ε x : ℝ) :
    deriv (smoothPositivePart ε) x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt ε x).deriv]
  exact ⟨sub_nonneg.mpr (smoothTransition.le_one _),
    sub_le_self _ (smoothTransition.nonneg _)⟩

theorem abs_deriv_le_one (ε x : ℝ) : |deriv (smoothPositivePart ε) x| ≤ 1 :=
  (abs_of_nonneg (deriv_mem_Icc ε x).1).trans_le (deriv_mem_Icc ε x).2

theorem deriv_zero_of_nonpos {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ 0) :
    deriv (smoothPositivePart ε) x = 0 := by
  rw [(hasDerivAt ε x).deriv, smoothTransition.one_of_one_le
    ((one_le_div (by positivity : 0 < 2 * ε)).mpr (by linarith)), sub_self]

theorem deriv_one_of_two_mul_le {ε x : ℝ} (hε : 0 < ε) (hx : 2 * ε ≤ x) :
    deriv (smoothPositivePart ε) x = 1 := by
  rw [(hasDerivAt ε x).deriv, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity : 0 ≤ 2 * ε)), sub_zero]

open Filter Topology

theorem tendsto {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (h : ∀ᶠ n in l, 0 < ε n) (hε : Tendsto ε l (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => smoothPositivePart (ε n) x) l (𝓝 (max x 0)) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [max_eq_right hx]
    exact tendsto_const_nhds.congr' (h.mono fun _ he => (zero_of_nonpos he hx).symm)
  rw [max_eq_left hx.le]
  have he : Tendsto (fun n => 2 * ε n) l (𝓝 0) := by simpa using hε.const_mul 2
  refine (show Tendsto (fun n => x - ε n) l (𝓝 x) by
    simpa using hε.const_sub x).congr' ?_
  filter_upwards [h, he.eventually (gt_mem_nhds hx)] with n hn hn'
  exact (eq_sub_of_two_mul_le hn hn'.le).symm

theorem tendsto_deriv {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (h : ∀ᶠ n in l, 0 < ε n) (hε : Tendsto ε l (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => deriv (smoothPositivePart (ε n)) x) l (𝓝 (if 0 < x then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt x 0 with hx | hx
  · rw [ite_eq_right hx.not_gt]
    exact h.mono fun _ he => (deriv_zero_of_nonpos he hx).symm
  rw [ite_eq_left hx]
  have he : Tendsto (fun n => 2 * ε n) l (𝓝 0) := by simpa using hε.const_mul 2
  filter_upwards [h, he.eventually (gt_mem_nhds hx)] with n hn hn'
  exact (deriv_one_of_two_mul_le hn hn'.le).symm

theorem monotone (ε : ℝ) : Monotone (smoothPositivePart ε) :=
  monotone_of_deriv_nonneg ((contDiff ε).differentiable (by simp))
    fun x => (deriv_mem_Icc ε x).1

theorem lipschitzWith (ε : ℝ) : LipschitzWith 1 (smoothPositivePart ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((contDiff ε).differentiable (by simp))
  intro x
  exact NNReal.coe_le_coe.mp (by simpa using abs_deriv_le_one ε x)

theorem monotone_deriv {ε : ℝ} (hε : 0 < ε) : Monotone (deriv (smoothPositivePart ε)) := by
  intro x y hxy
  rw [(hasDerivAt ε x).deriv, (hasDerivAt ε y).deriv]
  exact sub_le_sub_left (smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left (sub_le_sub_right hxy _) _)
      (by positivity))) _

end smoothPositivePart

/-- A smooth rising ramp. With smoothing width ε and length δ it is constant
outside [0, δ + 2ε] and has slope at most 1/δ. -/
noncomputable def smoothClippedRamp (ε δ x : ℝ) : ℝ :=
  (smoothPositivePart ε x - smoothPositivePart ε (x - δ)) / δ

namespace smoothClippedRamp

variable {ε δ x : ℝ}

theorem contDiff (ε δ : ℝ) : ContDiff ℝ ∞ (smoothClippedRamp ε δ) := by
  have h := smoothPositivePart.contDiff ε
  exact (h.sub (h.comp (contDiff_id.sub contDiff_const))).div_const _

theorem zero_of_nonpos (hε : 0 < ε) (hδ : 0 < δ) (hx : x ≤ 0) :
    smoothClippedRamp ε δ x = 0 := by
  rw [smoothClippedRamp, smoothPositivePart.zero_of_nonpos hε hx,
    smoothPositivePart.zero_of_nonpos hε (show x - δ ≤ 0 by linarith), sub_zero, zero_div]

theorem one_of_le (hε : 0 < ε) (hδ : 0 < δ) (hx : δ + 2 * ε ≤ x) :
    smoothClippedRamp ε δ x = 1 := by
  rw [smoothClippedRamp, smoothPositivePart.eq_sub_of_two_mul_le hε (by linarith : 2 * ε ≤ x),
    smoothPositivePart.eq_sub_of_two_mul_le hε (by linarith : 2 * ε ≤ x - δ),
    show x - ε - (x - δ - ε) = δ by ring, div_self hδ.ne']

theorem mem_Icc (ε : ℝ) (hδ : 0 < δ) (x : ℝ) : smoothClippedRamp ε δ x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := smoothPositivePart.monotone ε (sub_le_self x hδ.le)
  have h' := (smoothPositivePart.lipschitzWith ε).dist_le_mul x (x - δ)
  rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel, abs_of_nonneg hδ.le,
    NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr h)] at h'
  exact ⟨div_nonneg (sub_nonneg.mpr h) hδ.le, (div_le_one hδ).mpr h'⟩

theorem hasDerivAt (ε δ x : ℝ) :
    HasDerivAt (smoothClippedRamp ε δ)
      ((deriv (smoothPositivePart ε) x - deriv (smoothPositivePart ε) (x - δ)) / δ) x := by
  have hd := (smoothPositivePart.contDiff ε).differentiable (by simp)
  have h := (hd (x - δ)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const δ)
  simpa only [mul_one] using! ((hd x).hasDerivAt.sub h).div_const δ

theorem deriv_mem_Icc (hε : 0 < ε) (hδ : 0 < δ) (x : ℝ) :
    deriv (smoothClippedRamp ε δ) x ∈ Set.Icc (0 : ℝ) δ⁻¹ := by
  rw [(hasDerivAt ε δ x).deriv, ← one_div]
  exact ⟨div_nonneg (sub_nonneg.mpr (smoothPositivePart.monotone_deriv hε
    (sub_le_self _ hδ.le))) hδ.le, div_le_div_of_nonneg_right
      ((sub_le_self _ (smoothPositivePart.deriv_mem_Icc ε (x - δ)).1).trans
        (smoothPositivePart.deriv_mem_Icc ε x).2) hδ.le⟩

theorem monotone (hε : 0 < ε) (hδ : 0 < δ) : Monotone (smoothClippedRamp ε δ) :=
  monotone_of_deriv_nonneg ((contDiff ε δ).differentiable (by simp))
    fun x => (deriv_mem_Icc hε hδ x).1

theorem lipschitzWith (hε : 0 < ε) (hδ : 0 < δ) :
    LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ (smoothClippedRamp ε δ) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((contDiff ε δ).differentiable (by simp))
  intro x
  have h := deriv_mem_Icc hε hδ x
  apply NNReal.coe_le_coe.mp
  simpa only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg h.1] using! h.2

end smoothClippedRamp

end Real
