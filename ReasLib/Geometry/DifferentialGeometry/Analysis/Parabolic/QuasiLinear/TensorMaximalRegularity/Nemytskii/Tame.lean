/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSpace.Nemytskii
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem timeL2_norm_le_of_ae_three_bound
    {T : ℝ} {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedAddCommGroup W] (h : timeL2 X T) (p : timeL2 Y T) (q : timeL2 Z T) (r : timeL2 W T)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbound : ∀ᵐ t ∂(timeMeasure T), ‖h t‖ ≤ A * ‖p t‖ + B * ‖q t‖ + C * ‖r t‖) :
    ‖h‖ ≤ A * ‖p‖ + B * ‖q‖ + C * ‖r‖ := by
  exact Lp.norm_le_three_terms_of_ae hA hB hC hbound

variable {T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem nemytskiiTame_time_bound
    (ι : X →L[ℝ] H) {N : X → Y} {K : ℝ≥0} {Minf Dinf : ℝ}
    (hMinf : 0 ≤ Minf) (hDinf : 0 ≤ Dinf)
    (htame : ∀ (x x' : X),
      ‖N x - N x'‖ ≤
        (K : ℝ) * ((1 + max ‖ι x‖ ‖ι x'‖) * ‖x - x'‖ + max ‖x‖ ‖x'‖ * ‖ι (x - x')‖))
    (u v : timeL2 X T) (w w' : timeL2 Y T)
    (hw : w =ᵐ[timeMeasure T] fun t => N (u t))
    (hw' : w' =ᵐ[timeMeasure T] fun t => N (v t))
    (huM : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t)‖ ≤ Minf)
    (hvM : ∀ᵐ t ∂(timeMeasure T), ‖ι (v t)‖ ≤ Minf)
    (hdiff : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t - v t)‖ ≤ Dinf) :
    ‖w - w'‖ ≤
      (K : ℝ) * (1 + Minf) * ‖u - v‖ + (K : ℝ) * Dinf * ‖u‖ + (K : ℝ) * Dinf * ‖v‖ := by
  have hbound : ∀ᵐ t ∂(timeMeasure T),
      ‖(w - w') t‖ ≤
        ((K : ℝ) * (1 + Minf)) * ‖(u - v) t‖
          + ((K : ℝ) * Dinf) * ‖u t‖ + ((K : ℝ) * Dinf) * ‖v t‖ := by
    filter_upwards [Lp.coeFn_sub w w', hw, hw', Lp.coeFn_sub u v, huM, hvM, hdiff]
      with t htw htwu htwv htuv htuM htvM htdiff
    have huvnorm : ‖(u - v) t‖ = ‖u t - v t‖ := by rw [htuv, Pi.sub_apply]
    rw [htw, Pi.sub_apply, htwu, htwv, huvnorm]
    have h1 : (1 + max ‖ι (u t)‖ ‖ι (v t)‖) * ‖u t - v t‖ ≤ (1 + Minf) * ‖u t - v t‖ :=
      mul_le_mul_of_nonneg_right (by linarith [max_le htuM htvM]) (norm_nonneg _)
    have hmaxsum : max ‖u t‖ ‖v t‖ ≤ ‖u t‖ + ‖v t‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have h2 : max ‖u t‖ ‖v t‖ * ‖ι (u t - v t)‖ ≤ (‖u t‖ + ‖v t‖) * Dinf :=
      mul_le_mul hmaxsum htdiff (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    calc ‖N (u t) - N (v t)‖
        ≤ (K : ℝ) * ((1 + max ‖ι (u t)‖ ‖ι (v t)‖) * ‖u t - v t‖
            + max ‖u t‖ ‖v t‖ * ‖ι (u t - v t)‖) := htame (u t) (v t)
      _ ≤ (K : ℝ) * ((1 + Minf) * ‖u t - v t‖ + (‖u t‖ + ‖v t‖) * Dinf) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) K.coe_nonneg
      _ = ((K : ℝ) * (1 + Minf)) * ‖u t - v t‖
            + ((K : ℝ) * Dinf) * ‖u t‖ + ((K : ℝ) * Dinf) * ‖v t‖ := by ring
  have hA : 0 ≤ (K : ℝ) * (1 + Minf) := mul_nonneg K.coe_nonneg (by linarith)
  have hBC : 0 ≤ (K : ℝ) * Dinf := mul_nonneg K.coe_nonneg hDinf
  exact timeL2_norm_le_of_ae_three_bound (w - w') (u - v) u v hA hBC hBC hbound

omit [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem nemytskiiTame_time_bound_L2
    (ι : X →L[ℝ] H) {N : X → Y} {K : ℝ≥0} {Minf Dinf M₂ : ℝ}
    (hMinf : 0 ≤ Minf) (hDinf : 0 ≤ Dinf)
    (htame : ∀ (x x' : X),
      ‖N x - N x'‖ ≤
        (K : ℝ) * ((1 + max ‖ι x‖ ‖ι x'‖) * ‖x - x'‖ + max ‖x‖ ‖x'‖ * ‖ι (x - x')‖))
    (u v : timeL2 X T) (w w' : timeL2 Y T)
    (hw : w =ᵐ[timeMeasure T] fun t => N (u t))
    (hw' : w' =ᵐ[timeMeasure T] fun t => N (v t))
    (huM : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t)‖ ≤ Minf)
    (hvM : ∀ᵐ t ∂(timeMeasure T), ‖ι (v t)‖ ≤ Minf)
    (hdiff : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t - v t)‖ ≤ Dinf)
    (hu2 : ‖u‖ ≤ M₂) (hv2 : ‖v‖ ≤ M₂) :
    ‖w - w'‖ ≤ (K : ℝ) * (1 + Minf) * ‖u - v‖ + 2 * ((K : ℝ) * Dinf * M₂) := by
  refine le_trans
    (nemytskiiTame_time_bound ι hMinf hDinf htame u v w w' hw hw' huM hvM hdiff) ?_
  have hKD : 0 ≤ (K : ℝ) * Dinf := mul_nonneg K.coe_nonneg hDinf
  have hu : (K : ℝ) * Dinf * ‖u‖ ≤ (K : ℝ) * Dinf * M₂ := mul_le_mul_of_nonneg_left hu2 hKD
  have hv : (K : ℝ) * Dinf * ‖v‖ ≤ (K : ℝ) * Dinf * M₂ := mul_le_mul_of_nonneg_left hv2 hKD
  linarith

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
