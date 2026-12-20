/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.MellinTransform

/-!
# Uniform convergence of Mellin transforms on vertical strips

Two absolute moments of a common majorant suffice. The estimate is uniform
in the entire imaginary direction.
-/

public section

open Complex MeasureTheory Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem norm_cpow_le_endpoints {a b x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s.re ∈ Icc a b) :
    ‖(x : ℂ) ^ (s - 1)‖ ≤ x ^ (a - 1) + x ^ (b - 1) := by
  rw [norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
  rcases le_total x 1 with h | h
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith [hs.1])) (by positivity)
  exact le_add_of_nonneg_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le h (by linarith [hs.2]))

theorem tendstoUniformlyOn_mellin {a b : ℝ} {f : ℕ → ℝ → E} {g : ℝ → E} {M : ℝ → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Ioi 0)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hm : ∀ n, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ‖f n x‖ ≤ M x)
    (ht : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (ha : IntegrableOn (fun x ↦ M x * x ^ (a - 1)) (Ioi (0 : ℝ)))
    (hb : IntegrableOn (fun x ↦ M x * x ^ (b - 1)) (Ioi (0 : ℝ))) :
    TendstoUniformlyOn (fun n ↦ mellin (f n)) (mellin g) atTop {s : ℂ | s.re ∈ Icc a b} := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let w := fun x : ℝ ↦ x ^ (a - 1) + x ^ (b - 1)
  have hw : Integrable (fun x ↦ M x * w x) μ := by
    simp only [w, mul_add]
    exact ha.add hb
  have hpos : ∀ᵐ x ∂μ, 0 ≤ w x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : 0 < x := hx
    unfold w
    positivity
  have hmg : ∀ᵐ x ∂μ, ‖g x‖ ≤ M x := by
    filter_upwards [ht, ae_all_iff.mpr hm] with x hx h
    exact le_of_tendsto hx.norm (Eventually.of_forall h)
  have hi (u : ℝ → E) (hu : AEStronglyMeasurable u μ) (hum : ∀ᵐ x ∂μ, ‖u x‖ ≤ M x)
      (s : ℂ) (hs : s.re ∈ Icc a b) :
      Integrable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • u x) μ := by
    have hc : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) (Ioi 0) := by
      intro x hx
      exact (Complex.continuousAt_ofReal_cpow_const x _ (.inr (ne_of_gt hx))).continuousWithinAt
    refine hw.mono' ((hc.aestronglyMeasurable measurableSet_Ioi).smul hu) ?_
    filter_upwards [hum, ae_restrict_mem measurableSet_Ioi] with x h hx
    rw [norm_smul, mul_comm]
    exact mul_le_mul h (norm_cpow_le_endpoints hx hs) (norm_nonneg _) ((norm_nonneg _).trans h)
  have hwm : AEStronglyMeasurable w μ := by unfold w; fun_prop
  have hmaj (n : ℕ) : ∀ᵐ x ∂μ, ‖‖g x - f n x‖ * w x‖ ≤ M x * w x + M x * w x := by
    filter_upwards [hm n, hmg, hpos] with x hn h h₀
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) h₀), ← add_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans (add_le_add h hn)) h₀
  have hd : Tendsto (fun n ↦ ∫ x, ‖g x - f n x‖ * w x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x ↦ ‖g x - f n x‖ * w x) (f := fun _ ↦ 0)
      (fun x ↦ M x * w x + M x * w x)
      (fun n ↦ (hg.sub (hf n)).norm.mul hwm) (hw.add hw) hmaj (by
        filter_upwards [ht] with x hx
        simpa using ((tendsto_const_nhds (x := g x) |>.sub hx).norm.mul_const (w x)))
    simpa using h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn s hs
  rw [dist_eq_norm, mellin, mellin, ← integral_sub (hi g hg hmg s hs) (hi _ (hf n) (hm n) s hs)]
  apply lt_of_le_of_lt _ hn
  have hiw : Integrable (fun x ↦ ‖g x - f n x‖ * w x) μ :=
    (hw.add hw).mono' ((hg.sub (hf n)).norm.mul hwm) (hmaj n)
  refine norm_integral_le_of_norm_le hiw ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [← smul_sub, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_cpow_le_endpoints hx hs) (norm_nonneg _)
