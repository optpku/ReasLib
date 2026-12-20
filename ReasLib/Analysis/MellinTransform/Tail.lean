/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Linarith

/-!
# Mellin integrals over a ray

The sign convention matches the integral representation of a Dirichlet
series by its summatory function. A power bound at infinity suffices for
absolute convergence and analyticity to the right of that power.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable def mellinTail (a : ℝ) (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x in Ioi a, f x * (x : ℂ) ^ (-s - 1)

namespace mellinTail

variable {a q : ℝ} {f : ℝ → ℂ}

private theorem kernel (a : ℝ) (f : ℝ → ℂ) (s : ℂ) :
    (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) • (Ioi a).indicator f x) =
      (Ioi a).indicator (fun x : ℝ ↦ f x * (x : ℂ) ^ (-s - 1)) := by
  funext x
  by_cases hx : x ∈ Ioi a <;> simp [hx, mul_comm]

theorem eq_mellin (ha : 0 ≤ a) (f : ℝ → ℂ) (s : ℂ) :
    mellinTail a f s = mellin ((Ioi a).indicator f) (-s) := by
  rw [mellin, kernel, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right ha]
  rfl

private theorem bounds (a : ℝ) (ha : 0 < a) (hf : LocallyIntegrable f)
    (h : f =O[atTop] fun x : ℝ ↦ x ^ q) (b : ℝ) :
    LocallyIntegrableOn ((Ioi a).indicator f) (Ioi 0) ∧
    ((Ioi a).indicator f =O[atTop] fun x : ℝ ↦ x ^ (- -q)) ∧
    ((Ioi a).indicator f =O[𝓝[>] 0] fun x : ℝ ↦ x ^ (-b)) := by
  refine ⟨(hf.indicator measurableSet_Ioi).locallyIntegrableOn _, ?_, IsBigO.of_bound 1 ?_⟩
  · rw [neg_neg]
    exact h.congr' (by
      filter_upwards [eventually_gt_atTop a] with x hx
      exact (indicator_of_mem (mem_Ioi.mpr hx) f).symm) EventuallyEq.rfl
  · filter_upwards [Ioo_mem_nhdsGT ha] with x hx
    simp [indicator_of_notMem (show x ∉ Ioi a from not_lt.mpr hx.2.le)]

theorem integrableOn (ha : 0 < a) (hf : LocallyIntegrable f)
    (h : f =O[atTop] fun x : ℝ ↦ x ^ q) {s : ℂ} (hs : q < s.re) :
    IntegrableOn (fun x : ℝ ↦ f x * (x : ℂ) ^ (-s - 1)) (Ioi a) := by
  obtain ⟨hl, ht, h₀⟩ := bounds _ ha hf h ((-s).re - 1)
  have hi := mellinConvergent_of_isBigO_rpow (s := -s) hl ht (by simp [hs]) h₀
    (sub_lt_self _ zero_lt_one)
  rw [MellinConvergent, kernel, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet, Ioi_inter_Ioi] at hi
  simpa [max_eq_left ha.le, max_eq_right ha.le] using hi

theorem analyticOnNhd (ha : 0 < a) (hf : LocallyIntegrable f)
    (h : f =O[atTop] fun x : ℝ ↦ x ^ q) :
    AnalyticOnNhd ℂ (mellinTail a f) {s | q < s.re} := by
  rw [show mellinTail a f = fun s ↦ mellin ((Ioi a).indicator f) (-s) from
    funext (eq_mellin ha.le f)]
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  intro s hs
  change q < s.re at hs
  obtain ⟨hl, ht, h₀⟩ := bounds _ ha hf h ((-s).re - 1)
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hl ht (by simp [hs]) h₀
    (sub_lt_self _ zero_lt_one)
  exact (hd.comp s differentiableAt_fun_id.neg).differentiableWithinAt

end mellinTail

namespace mellinTail

variable {a b q : ℝ} {f : ℝ → ℂ} {s : ℂ}

/-- Split a Mellin integral at a finite cutoff. -/
theorem split (ha : 0 < a) (hab : a ≤ b) (hf : LocallyIntegrable f)
    (h : f =O[atTop] fun x : ℝ ↦ x ^ q) (hs : q < s.re) :
    mellinTail a f s = (∫ x in a..b, f x * (x : ℂ) ^ (-s - 1)) + mellinTail b f s := by
  have hi := integrableOn ha hf h hs
  rw [mellinTail, mellinTail, intervalIntegral.integral_of_le hab,
    ← setIntegral_union (Set.disjoint_left.mpr fun x hx hy ↦ hx.2.not_gt hy)
      measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hab)),
    Ioc_union_Ioi_eq_Ioi hab]

/-- A uniform bound on the integrand gives an explicit tail estimate at
every positive cutoff. -/
theorem norm_le {M : ℝ} (ha : 0 < a) (h : ∀ x > a, ‖f x‖ ≤ M) (hs : 0 < s.re) :
    ‖mellinTail a f s‖ ≤ M * (a ^ (-s.re) / s.re) := by
  have he : -s.re - 1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt he ha).const_mul M
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (ha.trans hx), sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_right (h x hx) (Real.rpow_nonneg (ha.trans hx).le _)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt he ha, sub_add_cancel, neg_div_neg_eq]

end mellinTail

/-- The convergent Mellin tail tends to zero as the cutoff tends to infinity. -/
theorem mellinTail.tendsto_zero {q : ℝ} {f : ℝ → ℂ} {s : ℂ}
    (hf : LocallyIntegrable f) (h : f =O[atTop] fun x : ℝ ↦ x ^ q) (hs : q < s.re) :
    Tendsto (fun b ↦ mellinTail b f s) atTop (𝓝 0) := by
  have ht := intervalIntegral_tendsto_integral_Ioi 1 (integrableOn zero_lt_one hf h hs)
    (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop)
  rw [← sub_self (mellinTail 1 f s)]
  refine (ht.const_sub _).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  exact sub_eq_iff_eq_add'.mpr (split zero_lt_one hb hf h hs)
