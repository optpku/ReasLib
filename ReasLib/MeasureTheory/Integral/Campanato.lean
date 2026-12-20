/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Integral.PowerMean
public import ReasLib.Analysis.SpecificLimits.Dyadic
public import ReasLib.Topology.MetricSpace.Holder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Campanato bounds on metric measure spaces

A lower volume estimate and decay of the integral of the oscillation suffice
to compare means. Dyadic summation then bounds the distance to the point value
at every point of continuity, including boundary points of the domain.
-/

public section

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {v : X → F} {p d α A V R : ℝ}

section Converse

variable [PseudoMetricSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  {s : Set X} {C β : ℝ≥0} {D : ℝ}

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Hölder control on a finite-measure set of bounded diameter implies integrability. -/
theorem HolderOnWith.integrableOn_of_dist_le (h : HolderOnWith C β v s)
    (hβ : 0 < β) (hs : MeasurableSet s) (hfin : μ s ≠ ∞)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) : IntegrableOn v s μ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  refine IntegrableOn.of_bound hfin.lt_top ((h.continuousOn hβ).aestronglyMeasurable hs)
    (C * D ^ (β : ℝ) + ‖v x‖) ?_
  filter_upwards [self_mem_ae_restrict hs] with y hy
  simpa only [dist_zero_right] using (dist_triangle (v y) (v x) 0).trans
    (add_le_add_left (h.dist_le_of_le hy hx (hd y hy x hx)) _)

/-- The reverse Campanato bound on arbitrary finite-measure sets of bounded diameter. -/
theorem HolderOnWith.meanOscillation_le_of_dist_le (h : HolderOnWith C β v s)
    (hβ : 0 < β) (hs : MeasurableSet s) (hfin : μ s ≠ ∞)
    (hD : 0 ≤ D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    (⨍ z in s, ‖v z - ⨍ w in s, v w ∂μ‖ ∂μ) ≤ C * D ^ (β : ℝ) := by
  by_cases h₀ : μ s = 0
  · simp only [setAverage_eq, measureReal_def, h₀, ENNReal.toReal_zero, inv_zero, zero_smul]
    exact mul_nonneg C.coe_nonneg (Real.rpow_nonneg hD _)
  obtain ⟨x, hx, y, hy, hav⟩ :=
    (h.integrableOn_of_dist_le hβ hs hfin hd).exists_norm_sub_ge_meanOscillation h₀ hfin
  exact hav.trans (by rw [← dist_eq_norm]; exact h.dist_le_of_le hx hy (hd x hx y hy))

end Converse

namespace MeasureTheory

private theorem power_decay {r m w I : ℝ} (hp : 1 ≤ p) (hA : 0 < A)
    (hV : 0 ≤ V) (hr : 0 < r) (hm : A * r ^ d ≤ m)
    (hw : 0 ≤ w) (h : w ^ p ≤ m⁻¹ * I) (hi : I ≤ V * r ^ (d + p * α)) :
    w ≤ (V / A) ^ p⁻¹ * r ^ α := by
  have hp₀ := zero_lt_one.trans_le hp
  have hs₀ : 0 < A * r ^ d := by positivity
  apply (Real.rpow_le_rpow_iff hw (by positivity) hp₀).mp
  refine h.trans ((mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (hs₀.le.trans hm))).trans ?_)
  have hInv := one_div_le_one_div_of_le hs₀ hm
  simp only [one_div] at hInv
  refine (mul_le_mul_of_nonneg_right hInv (show 0 ≤ V * r ^ (d + p * α) by positivity)).trans_eq ?_
  rw [Real.rpow_add hr, mul_comm p α, Real.rpow_mul hr.le,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow (by positivity) hp₀.ne']
  field_simp

omit [CompleteSpace F] in
theorem MemLp.integrableOn_meanOscillation_rpow {s : Set X}
    (hv : MemLp v (ENNReal.ofReal p) (μ.restrict s)) (hp : 1 ≤ p) (hs : μ s ≠ ∞) :
    IntegrableOn (fun x => ‖v x - ⨍ y in s, v y ∂μ‖ ^ p) s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs
  have hp₀ := zero_lt_one.trans_le hp
  simpa only [IntegrableOn, Pi.sub_apply, ENNReal.toReal_ofReal hp₀.le] using
    (hv.sub (memLp_const (⨍ y in s, v y ∂μ))).integrable_norm_rpow'

omit [CompleteSpace F] in
/-- Convert an integral power bound to a bound on the mean oscillation. -/
theorem MemLp.meanOscillation_le_of_power {s : Set X}
    (hv : MemLp v (ENNReal.ofReal p) (μ.restrict s)) (hp : 1 ≤ p)
    (hA : 0 < A) (hV : 0 ≤ V) {r : ℝ} (hr : 0 < r) (hs : A * r ^ d ≤ μ.real s)
    (hvar : (∫ y in s, ‖v y - ⨍ z in s, v z ∂μ‖ ^ p ∂μ) ≤ V * r ^ (d + p * α)) :
    (⨍ y in s, ‖v y - ⨍ z in s, v z ∂μ‖ ∂μ) ≤ (V / A) ^ p⁻¹ * r ^ α := by
  have hfin := (ENNReal.toReal_pos_iff.mp
    ((mul_pos hA (Real.rpow_pos_of_pos hr d)).trans_le hs)).2.ne
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfin
  let w := fun y => ‖v y - ⨍ z in s, v z ∂μ‖
  have hm : AEStronglyMeasurable w (μ.restrict s) :=
    (hv.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
  have hi : Integrable (fun y => ‖w y‖ ^ p) (μ.restrict s) := by
    simpa only [w, norm_norm, IntegrableOn] using hv.integrableOn_meanOscillation_rpow hp hfin
  refine (le_abs_self _).trans (power_decay hp hA hV hr hs (abs_nonneg _) ?_ hvar)
  have he := norm_average_rpow_le hp hm hi
  simpa only [w, Real.norm_eq_abs, abs_norm, setAverage_eq, smul_eq_mul] using he

/-- A comparison across scales, independent of the shape of the averaging sets. -/
theorem MemLp.norm_setAverage_sub_setAverage_le_of_power {s t : Set X}
    (hv : MemLp v (ENNReal.ofReal p) (μ.restrict t)) (hp : 1 ≤ p)
    (hst : s ⊆ t) (ht : μ t ≠ ∞) (hA : 0 < A) (hV : 0 ≤ V)
    {r : ℝ} (hr : 0 < r) (hs : A * (r / 2) ^ d ≤ μ.real s)
    (hvar : (∫ y in t, ‖v y - ⨍ z in t, v z ∂μ‖ ^ p ∂μ) ≤ V * r ^ (d + p * α)) :
    ‖(⨍ x in s, v x ∂μ) - (⨍ x in t, v x ∂μ)‖ ≤ (2 ^ d * V / A) ^ p⁻¹ * r ^ α := by
  have : IsFiniteMeasure (μ.restrict t) := isFiniteMeasure_restrict.mpr ht
  have hi : IntegrableOn v t μ := hv.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hs' := (mul_pos hA (Real.rpow_pos_of_pos (half_pos hr) d)).trans_le hs
  have hlow : A / 2 ^ d * r ^ d ≤ μ.real s := by
    refine le_trans (le_of_eq ?_) hs
    rw [Real.div_rpow hr.le (by norm_num)]
    ring
  have h := hi.norm_setAverage_sub_setAverage_rpow_le hst hs' hp
    (hv.integrableOn_meanOscillation_rpow hp ht)
  rw [show 2 ^ d * V / A = V / (A / 2 ^ d) by field_simp]
  exact power_decay hp (by positivity) hV hr hlow (norm_nonneg _) h hvar

end MeasureTheory

variable [MetricSpace X] [OpensMeasurableSpace X] {D : Set X} {x : X}

/-- Averages over shrinking intersections converge at points of relative continuity. -/
theorem ContinuousWithinAt.tendsto_setAverage_inter_ball (hv : ContinuousWithinAt v D x)
    (hD : MeasurableSet D) {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0))
    (hμ : ∀ᶠ i in l, 0 < μ.real (D ∩ ball x (r i)))
    (hi : ∀ᶠ i in l, IntegrableOn v (D ∩ ball x (r i)) μ) :
    Tendsto (fun i => ⨍ y in D ∩ ball x (r i), v y ∂μ) l (𝓝 (v x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδv⟩ := (Metric.continuousWithinAt_iff.mp hv) (ε / 2) (half_pos hε)
  filter_upwards [hr.eventually (gt_mem_nhds hδ), hμ, hi] with i hri hpos hvi
  obtain ⟨h₀, hfin⟩ := ENNReal.toReal_pos_iff.mp hpos
  rw [dist_comm, dist_eq_norm]
  refine (hvi.norm_sub_setAverage_le h₀.ne' hfin.ne (v x)).trans_lt ?_
  have hbound : (∫ y in D ∩ ball x (r i), ‖v x - v y‖ ∂μ) ≤
      (ε / 2) * μ.real (D ∩ ball x (r i)) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrableOn_const hfin.ne) ?_
    filter_upwards [ae_restrict_mem (hD.inter measurableSet_ball)] with y hy
    simpa only [dist_eq_norm, norm_sub_rev (v y)] using
      (hδv hy.1 ((mem_ball.mp hy.2).trans hri)).le
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)).trans_lt ?_
  rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
  exact half_lt_self hε

/-- Sum the oscillations over shrinking balls. Both the volume exponent `d`
and the averaging exponent `p` are real. -/
theorem ContinuousWithinAt.norm_sub_setAverage_le_of_campanato
    (hv : ContinuousWithinAt v D x) (hD : MeasurableSet D)
    (hvm : MemLp v (ENNReal.ofReal p) (μ.restrict D))
    (hp : 1 ≤ p) (hα : 0 < α) (hA : 0 < A) (hV : 0 ≤ V)
    (hμ : ∀ r ∈ Ioc (0 : ℝ) R, A * r ^ d ≤ μ.real (D ∩ ball x r))
    (hvar : ∀ r ∈ Ioc (0 : ℝ) R,
      (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z ∂μ‖ ^ p ∂μ) ≤
        V * r ^ (d + p * α))
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) R) :
    ‖v x - ⨍ y in D ∩ ball x r, v y ∂μ‖ ≤
      (2 ^ d * V / A) ^ p⁻¹ * r ^ α / (1 - 2 ^ (-α)) := by
  let ρ := fun n : ℕ => r / (2 : ℝ) ^ n
  let S := fun n => D ∩ ball x (ρ n)
  let av := fun n => ⨍ y in S n, v y ∂μ
  have hrn (n : ℕ) : ρ n ∈ Ioc 0 R :=
    ⟨div_pos hr.1 (by positivity), (div_le_self hr.1.le (one_le_pow₀ (by norm_num))).trans hr.2⟩
  have hpos (n : ℕ) : 0 < μ.real (S n) :=
    (mul_pos hA (Real.rpow_pos_of_pos (hrn n).1 d)).trans_le (hμ _ (hrn n))
  have hfin (n : ℕ) : μ (S n) ≠ ∞ := (ENNReal.toReal_pos_iff.mp (hpos n)).2.ne
  have hm (n : ℕ) : MemLp v (ENNReal.ofReal p) (μ.restrict (S n)) :=
    hvm.mono_measure (Measure.restrict_mono_set μ inter_subset_left)
  have hav : Tendsto av atTop (𝓝 (v x)) := by
    refine hv.tendsto_setAverage_inter_ball hD
      ((Real.tendsto_div_two_pow_nhdsGT hr.1).mono_right nhdsWithin_le_nhds) (Eventually.of_forall hpos) ?_
    filter_upwards with n
    have : IsFiniteMeasure (μ.restrict (S n)) := isFiniteMeasure_restrict.mpr (hfin n)
    exact (hm n).integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hstep (n : ℕ) : dist (av n) (av (n + 1)) ≤ (2 ^ d * V / A) ^ p⁻¹ * ρ n ^ α := by
    rw [dist_comm, dist_eq_norm]
    have hnext : ρ (n + 1) = ρ n / 2 := by simp only [ρ, pow_succ, div_mul_eq_div_div]
    have hs : S (n + 1) ⊆ S n :=
      inter_subset_inter_right _ (ball_subset_ball (by rw [hnext]; exact half_le_self (hrn n).1.le))
    exact (hm n).norm_setAverage_sub_setAverage_le_of_power hp hs (hfin n) hA hV (hrn n).1
      (by rw [← hnext]; exact hμ _ (hrn (n + 1))) (hvar _ (hrn n))
  simpa only [av, S, ρ, pow_zero, div_one, dist_comm _ (v x), dist_eq_norm] using
    Metric.dist_le_of_dyadic_steps hr.1 hα hstep hav 0

/-- A uniform local Hölder bound. Neither a doubling hypothesis nor an
upper bound on the measures of the balls enters the constant. -/
theorem MeasureTheory.exists_uniform_holder_bound_of_campanato
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hD : MeasurableSet D) (hp : 1 ≤ p) (hα : 0 < α) (hA : 0 < A) (hV : 0 ≤ V)
    (hμ : ∀ x ∈ D, ∀ r ∈ Ioc (0 : ℝ) R, A * r ^ d ≤ μ.real (D ∩ ball x r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : X → F, MemLp v (ENNReal.ofReal p) (μ.restrict D) →
      ContinuousOn v D →
      (∀ x ∈ D, ∀ r ∈ Ioc (0 : ℝ) R,
        (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z ∂μ‖ ^ p ∂μ) ≤
          V * r ^ (d + p * α)) →
      ∀ x ∈ D, ∀ y ∈ D, dist x y < R / 2 → ‖v x - v y‖ ≤ C * dist x y ^ α := by
  let K := (2 ^ d * V / A) ^ p⁻¹
  let q := (2 : ℝ) ^ (-α)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  have hden := sub_pos.mpr hq
  refine ⟨2 * K * ((1 - q)⁻¹ + 2 ^ α), by unfold K; positivity, ?_⟩
  intro v hvm hv hvar x hx y hy hxy
  by_cases he : x = y
  · simp [he, Real.zero_rpow hα.ne']
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr he
  have hR : 2 * r ∈ Ioc 0 R := ⟨by positivity, by unfold r; linarith⟩
  have hsmall : r ∈ Ioc 0 R := ⟨hr, by linarith [hR.2]⟩
  let B := fun z : X => D ∩ ball z r
  let T := D ∩ ball x (2 * r)
  let av := fun s => ⨍ z in s, v z ∂μ
  have htail (z) (hz : z ∈ D) : dist (av (B z)) (v z) ≤ K * r ^ α / (1 - q) := by
    rw [dist_comm, dist_eq_norm]
    exact (hv z hz).norm_sub_setAverage_le_of_campanato hD hvm hp hα hA hV
      (hμ z hz) (hvar z hz) hsmall
  have hfin : μ T ≠ ∞ := (ENNReal.toReal_pos_iff.mp
    ((mul_pos hA (Real.rpow_pos_of_pos hR.1 _)).trans_le (hμ x hx _ hR))).2.ne
  have hcross (z) (hz : z ∈ D) (hsub : B z ⊆ T) :
      dist (av (B z)) (av T) ≤ K * (2 * r) ^ α := by
    rw [dist_eq_norm]
    exact (hvm.mono_measure (Measure.restrict_mono_set μ inter_subset_left)).norm_setAverage_sub_setAverage_le_of_power
      hp hsub hfin hA hV hR.1
        (by rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact hμ z hz _ hsmall)
        (hvar x hx _ hR)
  have hpair : dist (av (B x)) (av (B y)) ≤ 2 * (K * (2 * r) ^ α) := by
    rw [two_mul]
    exact (dist_triangle_right _ _ (av T)).trans (add_le_add
      (hcross x hx (inter_subset_inter_right D (ball_subset_ball (by linarith))))
      (hcross y hy (inter_subset_inter_right D (ball_subset_ball' (by
        rw [dist_comm y x, two_mul])))))
  rw [← dist_eq_norm]
  refine (Metric.dist_le_of_approximations (htail x hx) (htail y hy) hpair).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hr.le]
  change _ = _ * r ^ α
  ring
