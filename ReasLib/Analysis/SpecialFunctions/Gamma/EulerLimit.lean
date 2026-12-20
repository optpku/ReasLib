/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MellinTransform.Convergence
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Euler's limit formula on vertical strips

The polynomial kernels on (0,n] are dominated by exp(-x) for all n.
The endpoint moments are the two real gamma integrals.
-/

public section
noncomputable section

open Filter Set MeasureTheory Topology

namespace Complex

private def eulerKernel (n : ℕ) : ℝ → ℂ :=
  (Ioc (0 : ℝ) n).indicator fun x ↦ (((1 - x / n) ^ n : ℝ) : ℂ)

private theorem norm_eulerKernel_le (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖eulerKernel n x‖ ≤ Real.exp (-x) := by
  unfold eulerKernel
  rcases le_or_gt x (n : ℝ) with h | h
  · rw [indicator_of_mem (mem_Ioc.mpr ⟨hx, h⟩),
      Complex.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h (by positivity))) _)]
    exact Real.one_sub_div_pow_le_exp_neg h
  rw [indicator_of_notMem (notMem_Ioc_of_gt h), norm_zero]
  exact (Real.exp_pos _).le

private theorem tendsto_eulerKernel {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ eulerKernel n x) atTop (𝓝 (Real.exp (-x) : ℂ)) := by
  refine ((continuous_ofReal.tendsto _).comp (Real.tendsto_one_add_div_pow_exp (-x))).congr' ?_
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  rw [Nat.ceil_le] at hn
  simp only [Function.comp_apply, neg_div, ← sub_eq_add_neg, eulerKernel,
    indicator_of_mem (mem_Ioc.mpr ⟨hx, hn⟩)]

private theorem mellin_eulerKernel {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    mellin (eulerKernel n) s = GammaSeq s n := by
  rw [GammaSeq_eq_approx_Gamma_integral hs hn,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n), mellin]
  trans ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) n).indicator
      (fun x : ℝ ↦ (((1 - x / n) ^ n : ℝ) : ℂ) * x ^ (s - 1)) t
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    by_cases ht : t ∈ Ioc (0 : ℝ) n <;> simp [eulerKernel, ht, mul_comm]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

/-- Uniformity in the full imaginary direction. -/
theorem tendstoUniformlyOn_GammaSeq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TendstoUniformlyOn (fun n s ↦ GammaSeq s n) Gamma atTop {s : ℂ | s.re ∈ Icc a b} := by
  let g := fun x : ℝ ↦ (Real.exp (-x) : ℂ)
  have h := tendstoUniformlyOn_mellin (f := eulerKernel) (g := g) (M := fun x ↦ Real.exp (-x))
    (fun n ↦ (Measurable.indicator (by fun_prop) measurableSet_Ioc).aestronglyMeasurable)
    (by unfold g; fun_prop)
    (by intro n; filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
          norm_eulerKernel_le n hx)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using tendsto_eulerKernel hx)
    (Real.GammaIntegral_convergent ha) (Real.GammaIntegral_convergent hb)
  intro u hu
  filter_upwards [h u hu, eventually_ne_atTop 0] with n hn hn' s hs
  have hp := ha.trans_le hs.1
  have he : mellin g s = Gamma s := by
    rw [Gamma_eq_integral hp, GammaIntegral, mellin]
    simp [g, smul_eq_mul, mul_comm]
  simpa only [he, mellin_eulerKernel hn' hp] using hn s hs

theorem tendstoLocallyUniformlyOn_GammaSeq :
    TendstoLocallyUniformlyOn (fun n s ↦ GammaSeq s n) Gamma atTop {s : ℂ | 0 < s.re} := by
  intro u hu z hz
  have hp : 0 < z.re := hz
  refine ⟨{s : ℂ | s.re ∈ Icc (z.re / 2) (z.re + 1)}, ?_,
    tendstoUniformlyOn_GammaSeq (half_pos hp) (by positivity) u hu⟩
  exact mem_nhdsWithin_of_mem_nhds
    (continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)))

end Complex
