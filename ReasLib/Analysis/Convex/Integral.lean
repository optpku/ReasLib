/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import ReasLib.MeasureTheory.Integral.EReal
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.Deriv
import ReasLib.Topology.Order.Connected

/-!
# Integrating convex functions and their right derivatives

Between two interior points of an interval, the increment of a real
convex function is the interval integral of its right derivative.
For an integrable random variable taking values in an interval, a
convex transform has integrable negative part, and Jensen's inequality
holds with an extended-real expectation. For a globally convex
transform, integrability of its positive part therefore suffices for
integrability of the transform.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 24 (right-derivative integral formula).
-/

public section

open MeasureTheory Set
open scoped ProbabilityTheory Topology

namespace ConvexOn

variable {I : Set ℝ} {φ : ℝ → ℝ} {a b : ℝ}

/-- On interior points of the interval, the increment
of a convex function is the interval integral of its right derivative. -/
-- On the unordered closed interval between the endpoints, monotonicity gives interval
-- integrability. Apply the right-derivative fundamental theorem of calculus there.
theorem sub_eq_intervalIntegral_rightDeriv
    (hφ : ConvexOn ℝ I φ) (ha : a ∈ interior I) (hb : b ∈ interior I) :
    φ b - φ a = ∫ x in a..b, derivWithin φ (Ioi x) x := by
  have huIcc : Set.uIcc a b ⊆ interior I :=
    hφ.1.interior.ordConnected.uIcc_subset ha hb
  have hcont : ContinuousOn φ (Set.uIcc a b) := by
    -- Every point of the integration interval lies in the interior, where `φ` is continuous.
    intro z hz
    exact hφ.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds (huIcc hz))
      |>.continuousWithinAt
  have hderiv :
      ∀ z ∈ Ioo (min a b) (max a b), HasDerivWithinAt φ (derivWithin φ (Ioi z) z) (Ioi z) z := by
    intro z hz
    exact hφ.hasDerivWithinAt_rightDeriv_of_mem_interior (huIcc (uIoo_subset_uIcc_self hz))
  have hmono : MonotoneOn (fun z ↦ derivWithin φ (Ioi z) z) (Set.uIcc a b) := by
    intro u hu v hv huv
    exact hφ.monotoneOn_rightDeriv (huIcc hu) (huIcc hv) huv
  have hint : IntervalIntegrable (fun z ↦ derivWithin φ (Ioi z) z) volume a b :=
    hmono.intervalIntegrable
  -- The right-derivative FTC applies on the compact interval between the two interior points.
  simpa using
    (intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hint).symm

end ConvexOn

namespace ConvexOn

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An integrable real function taking values almost everywhere in an interval is almost
everywhere constant when its expectation lies on the frontier of the interval. -/
private theorem ae_eq_const_of_integral_mem_frontier {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Set ℝ} {X : Ω → ℝ} (hX : Integrable X P)
    (hXI : ∀ᵐ ω ∂P, X ω ∈ I) (hI : OrdConnected I) (hm : P[X] ∈ frontier I) :
    X =ᵐ[P] fun _ ↦ P[X] := by
  have hc : Integrable (fun _ : Ω ↦ P[X]) P := integrable_const _
  have hmean : (∫ _ : Ω, P[X] ∂P) = P[X] := by
    rw [integral_const, probReal_univ, one_smul]
  rcases hI.subset_Ici_or_subset_Iic_of_mem_frontier hm with hright | hleft
  · exact ((integral_eq_iff_of_ae_le hc hX (hXI.mono fun _ hx ↦ hright hx)).mp hmean).symm
  · exact (integral_eq_iff_of_ae_le hX hc (hXI.mono fun _ hx ↦ hleft hx)).mp hmean.symm

/-- Jensen's inequality for an integrable real random variable taking values in a
set on which `φ` is convex. The negative part of `φ ∘ X` has finite expectation, and the
extended expectation of `φ(X)`, written canonically as the difference of the lower integrals of
its positive and negative parts, is at least `φ` evaluated at the expectation of `X`. -/
theorem le_ereal_integral {P : Measure Ω} [IsProbabilityMeasure P] {I : Set ℝ}
    {X : Ω → ℝ} {φ : ℝ → ℝ} (hX : Integrable X P) (hXI : ∀ᵐ ω ∂P, X ω ∈ I)
    (hφ : ConvexOn ℝ I φ) :
    (∫⁻ ω, ENNReal.ofReal (-φ (X ω)) ∂P) < ⊤ ∧
      (((∫⁻ ω, ENNReal.ofReal (φ (X ω)) ∂P) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-φ (X ω)) ∂P) : EReal)) ≥
        (φ (P[X]) : EReal) := by
  let m : ℝ := P[X]
  have hm_closure : m ∈ closure I := by
    -- the expectation of an interval-valued integrable random variable lies in the
    -- closure of the interval.
    simpa [m] using
      hφ.1.closure.integral_mem isClosed_closure
        (hXI.mono fun ω hω ↦ subset_closure hω) hX
  by_cases hm_int : m ∈ interior I
  · let t : ℝ := derivWithin φ (Ioi m) m
    let g : ℝ → ℝ := fun x ↦ t * x + (φ m - t * m)
    have hsupportingSlope : ∀ y ∈ I, φ m + t * (y - m) ≤ φ y := by
      refine (ConvexOn.supportingSlope_iff hφ hm_int).2 ?_
      dsimp [t]
      exact ⟨hφ.leftDeriv_le_rightDeriv_of_mem_interior hm_int, le_rfl⟩
    have hsupport : ∀ y ∈ I, g y ≤ φ y := by
      intro y hy
      have hy' := hsupportingSlope y hy
      dsimp [g] at hy' ⊢
      linarith
    have hg_int : Integrable (fun ω ↦ g (X ω)) P := by
      -- the supporting affine minorant is integrable because `X` is integrable.
      simpa [g] using (hX.const_mul t).add (integrable_const (φ m - t * m))
    have hgf : ∀ᵐ ω ∂P, g (X ω) ≤ φ (X ω) := by
      filter_upwards [hXI] with ω hω
      exact hsupport (X ω) hω
    obtain ⟨hneg_fin, hbound⟩ :=
      hg_int.integral_le_ereal_of_ae_le hgf
    have hg_expect : ∫ ω, g (X ω) ∂P = φ m := by
      -- the supporting affine minorant was chosen to touch `φ` at the barycenter.
      rw [show (fun ω ↦ g (X ω)) = fun ω ↦ t * X ω + (φ m - t * m) by
            funext ω
            simp [g]]
      rw [integral_add (hX.const_mul t) (integrable_const (φ m - t * m))]
      rw [integral_const_mul, integral_const, probReal_univ, one_smul]
      dsimp [m]
      ring
    refine ⟨hneg_fin, ?_⟩
    calc
      (((∫⁻ ω, ENNReal.ofReal (φ (X ω)) ∂P) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-φ (X ω)) ∂P) : EReal)) ≥
          ((∫ ω, g (X ω) ∂P : ℝ) : EReal) := hbound
      _ = (φ m : EReal) := by simp [hg_expect]
      _ = (φ (P[X]) : EReal) := by simp [m]
  · -- At a frontier point, the interval constraint forces almost sure constancy.
    have hm_frontier : m ∈ frontier I := by
      rw [frontier]
      exact ⟨hm_closure, hm_int⟩
    have hI : OrdConnected I := hφ.1.ordConnected
    have hX_const : X =ᵐ[P] fun _ ↦ m :=
      ae_eq_const_of_integral_mem_frontier hX hXI hI hm_frontier
    have hφX_eq : (fun ω ↦ φ (X ω)) =ᵐ[P] fun _ ↦ φ m := by
      refine hX_const.mono ?_
      intro ω hω
      simp [hω]
    have hconst_int : Integrable (fun _ : Ω ↦ φ m) P := integrable_const (φ m)
    have hconst_le : ∀ᵐ ω ∂P, φ m ≤ φ (X ω) := by
      filter_upwards [hφX_eq] with ω hω
      simp [hω]
    obtain ⟨hneg_fin, hbound⟩ :=
      hconst_int.integral_le_ereal_of_ae_le hconst_le
    refine ⟨hneg_fin, ?_⟩
    simpa [integral_const, probReal_univ, one_smul, m] using hbound

/-- The negative part of a globally convex transform of an integrable real random
variable on a probability space is integrable. -/
private lemma integrable_negPart_comp {μ : Measure Ω} {Y : Ω → ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hY : Integrable Y μ) (hφ : ConvexOn ℝ univ φ) :
    Integrable (fun ω ↦ (-φ (Y ω))⁺) μ := by
  obtain ⟨hneg_fin, -⟩ :=
    le_ereal_integral (I := univ) hY (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hφ
  have hφ_cont : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  have hmeas : AEStronglyMeasurable (fun ω ↦ (-φ (Y ω))⁺) μ :=
    (continuous_posPart.comp hφ_cont.neg).comp_aestronglyMeasurable hY.aestronglyMeasurable
  -- A nonnegative measurable real function is integrable if its lower integral is finite.
  exact
    (lintegral_ofReal_ne_top_iff_integrable hmeas
      (Filter.Eventually.of_forall fun _ ↦ posPart_nonneg _)).mp
      (ne_of_lt (by simpa [posPart_def] using hneg_fin))

/-- A globally convex transform `φ ∘ Y` of an integrable real random variable `Y` on a
probability space is integrable if the positive part of `φ ∘ Y` is integrable. -/
theorem integrable_comp_of_posPart {μ : Measure Ω} {Y : Ω → ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hφ : ConvexOn ℝ univ φ) (hY : Integrable Y μ)
    (hφ_pos : Integrable (fun ω ↦ (φ (Y ω))⁺) μ) :
    Integrable (fun ω ↦ φ (Y ω)) μ := by
  have hneg := integrable_negPart_comp hY hφ
  -- The transform is the difference between its positive and negative parts.
  refine (hφ_pos.sub hneg).congr ?_
  filter_upwards with ω
  by_cases hω : 0 ≤ φ (Y ω)
  · have hω_neg : -φ (Y ω) ≤ 0 := by linarith
    simp [posPart_def, hω, hω_neg]
  · have hω' : φ (Y ω) ≤ 0 := le_of_not_ge hω
    have hω_neg : 0 ≤ -φ (Y ω) := by linarith
    simp [posPart_def, hω', hω_neg]

end ConvexOn
