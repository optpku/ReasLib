/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Primitives of interval integrals

The interval-integral primitive of an interval-integrable real function is
continuous on the closed interval and has derivative equal to the integrand at
each interior point of continuity. Local integrability gives continuity of the
primitive on the whole real line. For a continuously differentiable path into a
Banach space, any representative of its derivative on the open interval
integrates to the difference of endpoint values.

A formula for a differentiable function vanishing at the outer endpoints of a
split interval evaluates the sum of two weighted derivative integrals in terms
of the value at the split point.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 5.3.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

/-- The interval-integral primitive of an interval-integrable real function is continuous
on the closed interval and has derivative equal to the integrand at every interior
point where the integrand is continuous. -/
theorem intervalIntegral.continuousOn_primitive_and_hasDerivAt
    {a b : ℝ} {f : ℝ → ℝ}
    (hinteg : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Set.Icc a b) ∧
      ∀ {c}, c ∈ Set.Ioo a b → ContinuousAt f c →
        HasDerivAt (fun x => ∫ t in a..x, f t) (f c) c := by
  have hint : IntegrableOn f (Set.uIcc a b) volume :=
    (intervalIntegrable_iff' (f := f) (μ := volume) (a := a) (b := b)).1 hinteg
  have hcont_u :
      ContinuousOn (fun x => ∫ t in a..x, f t) (Set.uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f) hint
  have hcont :
      ContinuousOn (fun x => ∫ t in a..x, f t) (Set.Icc a b) :=
    hcont_u.mono Set.Icc_subset_uIcc
  refine ⟨hcont, ?_⟩
  intro c hc hcontc
  have hc' : c ∈ Set.uIcc a b := Set.mem_uIcc_of_le hc.1.le hc.2.le
  have hsub : Set.uIcc a c ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc_left hc'
  have hint_ac : IntervalIntegrable f volume a c := hinteg.mono_set hsub
  have hmem : Set.uIcc a b ∈ 𝓝 c := by
    have hab : a < b := lt_trans hc.1 hc.2
    simpa [Set.uIcc_of_lt hab] using (Icc_mem_nhds hc.1 hc.2)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 c) := by
    refine AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem ?_ hmem
    exact hint.integrable.aestronglyMeasurable
  exact intervalIntegral.integral_hasDerivAt_right hint_ac hmeas hcontc

/-- For a function differentiable on both closed pieces of a split interval, with
interval-integrable derivative and zero outer endpoint values, the sum of the two
weighted derivative integrals is the difference of the weights times the value at the cut. -/
theorem intervalIntegral.integral_const_mul_deriv_add_integral_const_mul_deriv
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (f0 f1 : ℝ) (v : ℝ → ℝ)
    (hderiv_left : ∀ x ∈ Set.Icc a c, DifferentiableAt ℝ v x)
    (hderiv_right : ∀ x ∈ Set.Icc c b, DifferentiableAt ℝ v x)
    (hint_left : IntervalIntegrable (deriv v) volume a c)
    (hint_right : IntervalIntegrable (deriv v) volume c b)
    (hva : v a = 0) (hvb : v b = 0) :
    (∫ x in a..c, f0 * deriv v x) + (∫ x in c..b, f1 * deriv v x) =
      (f0 - f1) * v c := by
  -- Convert differentiability on each closed interval to the unordered interval used by FTC.
  have hleft : (∫ x in a..c, deriv v x) = v c - v a :=
    intervalIntegral.integral_deriv_eq_sub
      (by simpa only [Set.uIcc_of_le hac] using hderiv_left) hint_left
  have hright : (∫ x in c..b, deriv v x) = v b - v c :=
    intervalIntegral.integral_deriv_eq_sub
      (by simpa only [Set.uIcc_of_le hcb] using hderiv_right) hint_right
  -- Pull out each weight, substitute the endpoint differences, and cancel the outer values.
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hleft, hright, hva, hvb]
  ring

/-- The interval-integral primitive based at zero of a locally volume-integrable real function
is continuous on all of `ℝ`. -/
theorem intervalIntegral.continuous_primitive_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) :
    Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f s) := by
  -- Local integrability upgrades to interval integrability on each compact interval.
  refine intervalIntegral.continuous_primitive ?_ 0
  intro a b
  exact (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

open Set
open scoped ContDiff

namespace ContDiffOn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : ℝ} {n : ℕ∞ω} {g d : ℝ → F}

/-- A derivative represented on the open interval is integrable regardless of its endpoint values. -/
theorem intervalIntegrable_of_eqOn_deriv (h : ContDiffOn ℝ n g (Icc a b))
    (hn : 1 ≤ n) (hab : a ≤ b) (hd : EqOn d (deriv g) (Ioo a b)) :
    IntervalIntegrable d volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  have hcont := h.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) hn
  refine (hcont.intervalIntegrable_of_Icc hab).congr_uIoo ?_
  rw [uIoo_of_le hab]
  intro x hx
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).trans (hd hx).symm

/-- The endpoint formula for a derivative prescribed only in the open interval. -/
theorem integral_eq_sub_of_eqOn_deriv [CompleteSpace F] (h : ContDiffOn ℝ n g (Icc a b))
    (hn : 1 ≤ n) (hab : a ≤ b) (hd : EqOn d (deriv g) (Ioo a b)) :
    ∫ x in a..b, d x = g b - g a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab h.continuousOn _
    (h.intervalIntegrable_of_eqOn_deriv hn hab hd)
  intro x hx
  rw [hd hx]
  exact ((h.differentiableOn (zero_lt_one.trans_le hn).ne').differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt

end ContDiffOn
