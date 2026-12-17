/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Volume.MomentTail
public import ReasLib.Analysis.Convex.Volume.Grunbaum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dimension-free bound on the third moment of an affine observable

The proof applies the multiplicative Brunn–Minkowski inequality at the midpoint
of two halfspace cuts. Chebyshev controls the masses of the two complementary
tails. No density formula for sections of the convex body is required.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ConvexVolume

private theorem contract_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ} {s t : ℝ}
    (hz : Measurable Z)
    (hi : Integrable (fun x => Z x ^ 2) μ)
    (hs : 0 ≤ s) (hv : (∫ x, Z x ^ 2 ∂μ) ≤ s^2 * μ.real univ)
    (ht : 0 < t) (hst : 8*s ≤ t)
    (hm : μ.real {x | 3*t < Z x} * μ.real {x | -t < Z x} ≤
      μ.real {x | t < Z x} ^ 2) :
    63 * μ.real {x | 3*t < Z x} ≤ μ.real {x | t < Z x} := by
  let M := μ.real univ
  let A := {x | t < Z x}
  let B := {x | -t < Z x}
  let C := {x | 3*t < Z x}
  let D := {x | t^2 ≤ Z x ^ 2}
  have h0 : 0 ≤ M := measureReal_nonneg
  have hC : 0 ≤ μ.real C := measureReal_nonneg
  have hA : 0 ≤ μ.real A := measureReal_nonneg
  have hD : 64 * μ.real D ≤ M := by
    have hm' : t^2 * μ.real D ≤ ∫ x, Z x^2 ∂μ :=
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi _
    have h1 : 64*s^2 ≤ t^2 := by nlinarith [sq_le_sq₀ (by positivity) ht.le |>.mpr hst]
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    have h3 : t^2 * (64 * μ.real D) ≤ t^2 * M := by
      change _ ≤ s^2 * M at hv
      linarith only [hm', hv, h2]
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp h3
  have h1 : μ.real A ≤ μ.real D := by
    refine measureReal_mono ?_
    intro x hx
    exact pow_le_pow_left₀ ht.le (show t < Z x from hx).le 2
  have h2 : μ.real Bᶜ ≤ μ.real D := by
    refine measureReal_mono ?_
    intro x hx
    have hh : Z x ≤ -t := not_lt.mp hx
    change t^2 ≤ Z x^2
    simpa using pow_le_pow_left₀ ht.le (show t ≤ -Z x by linarith) 2
  have hmeas : MeasurableSet B := measurableSet_lt measurable_const hz
  rw [measureReal_compl hmeas] at h2
  change M - μ.real B ≤ μ.real D at h2
  have h3 : 63 * μ.real A ≤ μ.real B := by linarith only [hD,h1,h2]
  rcases hA.eq_or_lt with h|h
  · have hca : μ.real C ≤ μ.real A := by
      refine measureReal_mono ?_
      intro x hx
      exact (show t < 3*t by linarith).trans hx
    change 63 * μ.real C ≤ μ.real A
    linarith only [h,hC,hca]
  · refine (mul_le_mul_iff_left₀ h).mp ?_
    change μ.real C * μ.real B ≤ μ.real A ^ 2 at hm
    change 63 * μ.real C * μ.real A ≤ μ.real A * μ.real A
    linarith only [hm, mul_le_mul_of_nonneg_left h3 hC]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : Set E} {Z : E → ℝ}

private theorem tail_midpoint (ho : IsOpen U) (hc : Convex ℝ U) (hf : volume U ≠ ⊤)
    (hz : Continuous Z) (ha : ∀ x y, Z ((1/2:ℝ) • x + (1/2:ℝ) • y) = (Z x + Z y)/2)
    (t : ℝ) :
    (volume.restrict U).real {x | 3*t < Z x} * (volume.restrict U).real {x | -t < Z x} ≤
      (volume.restrict U).real {x | t < Z x} ^ 2 := by
  let T := fun s : ℝ => {x | s < Z x} ∩ U
  have hot (s : ℝ) : IsOpen (T s) := (isOpen_lt continuous_const hz).inter ho
  have hft (s : ℝ) : volume (T s) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right hf
  have he (s : ℝ) : (volume.restrict U).real {x | s < Z x} = volume.real (T s) :=
    measureReal_restrict_apply (isOpen_lt continuous_const hz).measurableSet
  rw [he, he, he]
  have hm := BrunnMinkowski.open_bound_inner (hot (3*t)) (hot (-t)) (hot t)
    (hft _) (hft _) (hft _) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by
      intro x hx y hy
      refine ⟨?_, hc hx.2 hy.2 (by norm_num) (by norm_num) (by norm_num)⟩
      change t < Z _
      rw [ha]
      linarith [show 3*t < Z x from hx.1, show -t < Z y from hy.1])
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hm
  have hsq := pow_le_pow_left₀ (by positivity) hm 2
  rwa [mul_pow, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg] at hsq

private theorem cubic_le_open (ho : IsOpen U) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hz : Continuous Z) (ha : ∀ x y, Z ((1/2:ℝ) • x + (1/2:ℝ) • y) = (Z x + Z y)/2)
    {s : ℝ} (hs : 0 ≤ s) (hv : (∫ x in U, Z x^2) ≤ s^2 * volume.real U) :
    (∫ x in U, Z x^3) ≤ 27648 * s^3 * volume.real U := by
  have hf : volume U ≠ ⊤ := hb.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by rwa [Measure.restrict_apply_univ,
    lt_top_iff_ne_top]⟩
  have hi (n : ℕ) : Integrable (fun x => Z x ^ n) (volume.restrict U) :=
    ((hz.pow n).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hμ : (volume.restrict U).real univ = volume.real U := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    rfl
  have h := cube_of_tail (a := 8*s) (by positivity) (hi 3) (fun t ht hst =>
    contract_tail hz.measurable (hi 2) hs (by rwa [hμ]) ht hst (tail_midpoint ho hc hf hz ha t))
  rw [hμ] at h
  linarith only [h]

/-- Cubic moment bound for an affine observable on a bounded convex body.
The root-mean-square parameter need not be strictly positive. -/
theorem abs_integral_cube_le (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hz : Continuous Z) (ha : ∀ x y, Z ((1/2:ℝ) • x + (1/2:ℝ) • y) = (Z x + Z y)/2)
    {s : ℝ} (hs : 0 ≤ s) (hv : (∫ x in U, Z x^2) ≤ s^2 * volume.real U) :
    |∫ x in U, Z x^3| ≤ 27648 * s^3 * volume.real U := by
  have he := interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)
  rw [← measureReal_congr he, ← Measure.restrict_congr_set he] at hv ⊢
  have hb' := hb.subset (interior_subset (s := U))
  rw [abs_le]
  constructor
  · have ha' : ∀ x y, -Z ((1/2:ℝ) • x + (1/2:ℝ) • y) = (-Z x + -Z y)/2 := by
      intro x y
      rw [ha]
      ring
    have h := cubic_le_open (Z := fun x => -Z x) isOpen_interior hc.interior hb'
      hz.neg ha' hs (by simpa using hv)
    rw [neg_le]
    simpa only [(show Odd 3 by decide).neg_pow, integral_neg] using h
  · exact cubic_le_open isOpen_interior hc.interior hb' hz ha hs hv

end ConvexVolume
