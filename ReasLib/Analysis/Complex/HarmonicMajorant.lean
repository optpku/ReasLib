/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Harmonic.Poisson

/-!
# Harmonic majorants on disks

A nonnegative upper bound on a circle controls a harmonic function inside
the disk through the Poisson kernel. Discrete exceptions do not change the
estimate.
-/

public section
open Complex Real InnerProductSpace Set Metric Filter

variable {c z : ℂ} {R : ℝ}

theorem Real.circleAverage_mono_codiscrete {f g : ℂ → ℝ} (hR : R ≠ 0)
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R)
    (h : f ≤ᶠ[codiscreteWithin (sphere c |R|)] g) :
    circleAverage f c R ≤ circleAverage g c R := by
  have he : f =ᶠ[codiscreteWithin (sphere c |R|)] fun x ↦ min (f x) (g x) := by
    filter_upwards [h] with x hx using (min_eq_left hx).symm
  rw [circleAverage_congr_codiscreteWithin he hR]
  exact circleAverage_mono (hf.congr_codiscreteWithin he) hg (fun _ _ ↦ min_le_right _ _)

theorem Complex.poissonKernel_nonneg_of_mem_sphere {u : ℂ} (hu : u ∈ sphere c R)
    (hz : z ∈ ball c R) : 0 ≤ poissonKernel c z u := by
  rw [poissonKernel_def]
  have h : ‖z - c‖ < ‖u - c‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hu]
    exact mem_ball.mp hz
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h.le 2)) (sq_nonneg _)

/-- An upper bound may fail on a discrete subset of the boundary.
Only the majorant needs to be nonnegative. -/
theorem InnerProductSpace.HarmonicOnNhd.le_mul_circleAverage_of_majorant
    {f g : ℂ → ℝ} (hf : HarmonicOnNhd f (closedBall c R)) (hz : z ∈ ball c R)
    (hg : CircleIntegrable g c R) (h : ∀ᶠ u in codiscreteWithin (sphere c R), f u ≤ g u ∧ 0 ≤ g u) :
    f z ≤ (R + ‖z - c‖) / (R - ‖z - c‖) * circleAverage g c R := by
  have hr := pos_of_mem_ball hz
  have hne : z ∉ sphere c |R| := by
    rw [abs_of_pos hr, mem_sphere]
    exact (mem_ball.mp hz).ne
  have hint : CircleIntegrable ((re ∘ herglotzRieszKernel c z) • f) c R := by
    have hu := continuousOn_herglotzRieszKernel_sphere hne
    rw [abs_of_pos hr] at hu
    exact ContinuousOn.circleIntegrable hr.le
      ((continuous_re.comp_continuousOn hu).smul (hf.continuousOn.mono sphere_subset_closedBall))
  rw [← hf.circleAverage_re_herglotzRieszKernel_smul hz, ← smul_eq_mul, ← circleAverage_smul]
  refine circleAverage_mono_codiscrete hr.ne' hint hg.const_smul ?_
  rw [abs_of_pos hr]
  filter_upwards [h, (codiscreteWithin_le_codiscrete_inf_principal (sphere c R)).trans
    inf_le_right (mem_principal_self _)] with u hu hus
  have hn := poissonKernel_nonneg_of_mem_sphere hus hz
  rw [poissonKernel_eq_re_herglotzRieszKernel] at hn
  have hk : (re ∘ herglotzRieszKernel c z) u ≤ (R + ‖z - c‖) / (R - ‖z - c‖) := by
    rw [Function.comp_apply, herglotzRieszKernel_def]
    exact re_herglotzRieszKernel_le hus hz
  exact (mul_le_mul_of_nonneg_left hu.1 hn).trans (mul_le_mul_of_nonneg_right hk hu.2)
