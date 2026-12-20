/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Meromorphic.PartialFractions
import ReasLib.NumberTheory.LSeries.ZeroHeatTrace
import Mathlib.Analysis.Complex.Convex

/-!
# The poles of the arithmetic heat resolvent

The Laplace transform of the arithmetic heat expression continues
meromorphically, with simple poles at the centered squares of the zeros.
Reflection pairs the two preimages with the same multiplicity. In
particular, detecting the critical line only requires analytic interpolation
of the transform on a sequence accumulating in the slit plane.
-/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace riemannZeta

/-- Exponents in the unconditional Gaussian explicit formula. -/
def NontrivialZero.centeredSquare (ρ : NontrivialZero) : ℂ := ((ρ : ℂ) - 1/2) ^ 2

theorem NontrivialZero.centeredSquare_eq_iff (σ ρ : NontrivialZero) :
    σ.centeredSquare = ρ.centeredSquare ↔ σ = ρ ∨ σ = ρ.reflect := by
  rw [centeredSquare, centeredSquare, sq_eq_sq_iff_eq_or_eq_neg, sub_left_inj,
    Subtype.ext_iff, Subtype.ext_iff, coe_reflect]
  refine or_congr Iff.rfl ?_
  constructor <;> intro h <;> linear_combination h

theorem NontrivialZero.centeredSquare_notMem_slitPlane_iff (ρ : NontrivialZero) :
    ρ.centeredSquare ∉ slitPlane ↔ (ρ : ℂ).re = 1/2 := by
  have hn : ¬0 < ρ.centeredSquare.re := not_lt.mpr (ρ.centered_sq_re_lt.le.trans (by norm_num))
  have he : ρ.centeredSquare.im = 2 * (ρ : ℂ).im * ((ρ : ℂ).re - 1/2) := by
    simp [centeredSquare, sq]; ring
  simp [mem_slitPlane_iff, hn, he, ρ.im_ne_zero, sub_eq_zero]

theorem summable_heatFractions :
    SummablePartialFractions NontrivialZero.centeredSquare
      (fun ρ ↦ (order ρ : ℝ)) := by
  refine ⟨⟨1, one_pos, NontrivialZero.one_le_order⟩, 1, ?_, ?_⟩
  · intro ρ h
    have hr := congrArg Complex.re h
    rw [one_re] at hr
    exact (by norm_num : ¬ (1 : ℝ) < -(169 / 4))
      (hr.trans_lt ρ.centered_sq_re_lt)
  · simpa only [ofReal_intCast, NontrivialZero.centeredSquare] using
      (resolvent_heatExpression (s := 1) (by norm_num)).2.summable

/-- Meromorphic continuation of the arithmetic heat resolvent. -/
def continuedHeatResolvent : ℂ → ℂ :=
  partialFractionSum NontrivialZero.centeredSquare (fun ρ ↦ (order ρ : ℝ))

theorem meromorphic_continuedHeatResolvent : Meromorphic continuedHeatResolvent :=
  summable_heatFractions.meromorphic

theorem heatResolvent_eq {s : ℂ} (hs : -(169 / 4) < s.re) :
    heatResolvent s = continuedHeatResolvent s := by
  simpa only [continuedHeatResolvent, partialFractionSum, NontrivialZero.centeredSquare,
    ofReal_intCast] using (resolvent_heatExpression hs).2.tsum_eq.symm

theorem order_continuedHeatResolvent (ρ : NontrivialZero) :
    meromorphicOrderAt continuedHeatResolvent ρ.centeredSquare = -1 :=
  summable_heatFractions.order_eq_neg_one ρ

/-- Each centered square has two preimages. They have equal order by the
functional equation, so the residue is twice their common multiplicity. -/
theorem residue_continuedHeatResolvent (ρ : NontrivialZero) :
    residue continuedHeatResolvent ρ.centeredSquare = 2 * order ρ := by
  classical
  have he : (summable_heatFractions.finite_fiber ρ.centeredSquare).toFinset =
      {ρ, ρ.reflect} := by
    ext σ
    simp [NontrivialZero.centeredSquare_eq_iff]
  have hn : ρ ≠ ρ.reflect := by
    intro h
    have hi := congrArg (fun z : NontrivialZero ↦ (z : ℂ).im) h
    simp only [NontrivialZero.coe_reflect, sub_im, one_im] at hi
    exact ρ.im_ne_zero (by linarith)
  rw [continuedHeatResolvent, summable_heatFractions.residue_eq,
    summable_heatFractions.weightAt_eq_sum, he, Finset.sum_pair hn, ρ.order_reflect,
    ofReal_add, ofReal_intCast, two_mul]

theorem analyticOnNhd_heatResolvent :
    AnalyticOnNhd ℂ heatResolvent {s | -(169 / 4) < s.re} := by
  intro s hs
  have h : ∀ᶠ z : ℂ in 𝓝 s, -(169 / 4) < z.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds hs)
  have ha : AnalyticAt ℂ continuedHeatResolvent s := by
    refine (summable_heatFractions.analyticAt_iff s).mpr fun ρ he ↦ ?_
    exact (ρ.centered_sq_re_lt.trans hs).ne (congrArg Complex.re he)
  exact ha.congr (h.mono fun _ hz ↦ (heatResolvent_eq hz).symm)

end riemannZeta

open riemannZeta

/-- The spectral poles all lie on the negative real axis exactly on RH. -/
theorem riemannHypothesis_iff_analytic_continuedHeatResolvent :
    RiemannHypothesis ↔ AnalyticOnNhd ℂ continuedHeatResolvent slitPlane := by
  rw [riemannHypothesis_iff_riemannXi, continuedHeatResolvent,
    summable_heatFractions.analyticOnNhd_iff]
  simp only [NontrivialZero.centeredSquare_notMem_slitPlane_iff]
  exact ⟨fun h ρ ↦ h ρ ρ.property, fun h s hs ↦ h ⟨s, hs⟩⟩

/-- Even local interpolation of the arithmetic expression at one interior
point forces the absence of poles throughout the slit plane. -/
theorem riemannHypothesis_iff_heatResolvent_interpolation :
    RiemannHypothesis ↔ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F slitPlane ∧
      ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = heatResolvent s := by
  have h : ∀ᶠ s in 𝓝[≠] (1 : ℂ), heatResolvent s = continuedHeatResolvent s := by
    have he : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), -(169 / 4) < z.re :=
      continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ hz ↦ heatResolvent_eq hz
  rw [riemannHypothesis_iff_analytic_continuedHeatResolvent, continuedHeatResolvent,
    summable_heatFractions.analyticOnNhd_iff,
    ← summable_heatFractions.exists_analytic_iff (starConvex_one_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected
      (show (1 : ℂ) ∈ slitPlane by simp)]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  exact frequently_congr (h.mono fun _ hz ↦ by rw [hz]; rfl)

/-- The interpolation test works for any family of parameters having
a punctured limit at one in the half-plane of convergence. -/
theorem riemannHypothesis_iff_heatResolvent_samples {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℂ} (hu : Tendsto u l (𝓝[≠] (1 : ℂ))) (hs : ∀ i, -(169 / 4) < (u i).re) :
    RiemannHypothesis ↔ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F slitPlane ∧
      ∀ i, F (u i) = heatResolvent (u i) := by
  refine ⟨fun h ↦ ⟨_, riemannHypothesis_iff_analytic_continuedHeatResolvent.mp h,
    fun i ↦ (heatResolvent_eq (hs i)).symm⟩, ?_⟩
  rintro ⟨F, ha, he⟩
  exact riemannHypothesis_iff_heatResolvent_interpolation.mpr
    ⟨F, ha, hu.frequently (Eventually.of_forall he).frequently⟩

/-- A criterion involving no zeros. The prescribed data are the arithmetic
heat integrals at the positive real parameters `1 + 1/(n+1)`. -/
theorem riemannHypothesis_iff_heatIntegral_samples :
    RiemannHypothesis ↔ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F slitPlane ∧
      ∀ n : ℕ, let s : ℝ := 1 + 1 / ((n : ℝ) + 1)
        F s = ((∫ t : ℝ in Ioi 0, Real.exp (-s * t) * heatExpression t : ℝ) : ℂ) := by
  let u (n : ℕ) := 1 + 1 / ((n : ℝ) + 1)
  have hu : Tendsto (fun n ↦ (u n : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h : Tendsto u atTop (𝓝 1) := by
        simpa only [add_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      simpa only [ofReal_one] using h.ofReal
    · exact mem_compl_singleton_iff.mpr (by
        rw [← ofReal_one, ne_eq, ofReal_inj]
        exact ne_of_gt (lt_add_of_pos_right _ (by positivity)))
  have hs (n : ℕ) : -(169 / 4) < (u n : ℂ).re := by
    rw [ofReal_re]; unfold u; exact lt_trans (by norm_num : -(169 / 4) < (0 : ℝ)) (by positivity)
  simpa only [heatResolvent_ofReal, u] using riemannHypothesis_iff_heatResolvent_samples hu hs
