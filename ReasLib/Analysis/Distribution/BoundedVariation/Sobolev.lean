/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Approximation
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Critical Sobolev bounds for functions of bounded variation

Ambient smooth approximation on domains with bounded BV extension yields uniform
Sobolev bounds on BV closed balls. The critical exponent is finite in dimensions
greater than one, with an essential supremum bound in dimension one.
-/

public section

noncomputable section

open scoped ContDiff NNReal

namespace VariationalRegularization

variable {d : ℕ}

namespace BVCompactness

/-- The BV Sobolev exponent is `∞` in dimension one and the ratio
`d / (d - 1)` in all other dimensions, with natural subtraction in the denominator. -/
@[expose]
def criticalExponent (d : ℕ) : ENNReal :=
  if d = 1 then ⊤ else (d : ENNReal) / ((d - 1 : ℕ) : ENNReal)

/-- The one-dimensional endpoint convention for `criticalExponent`. -/
theorem criticalExponent_one :
    criticalExponent 1 = ⊤ := by
  -- The source convention is built into the definition by the `d = 1` branch.
  simp [criticalExponent]

/-- Away from the endpoint case `d = 1`, `criticalExponent` is the usual ratio
`d / (d - 1)`. -/
theorem criticalExponent_eq_div_of_ne_one
    {d : ℕ}
    (hd1 : d ≠ 1) :
    criticalExponent d = (d : ENNReal) / ((d - 1 : ℕ) : ENNReal) := by
  -- Unfold the branch definition once and discard the one-dimensional case.
  simp [criticalExponent, hd1]

/-- The critical Sobolev exponent is at least `1` in positive dimension. -/
theorem one_le_criticalExponent
    (hd : 1 ≤ d) :
    1 ≤ criticalExponent d := by
  by_cases h1 : d = 1
  · -- In one dimension the endpoint is `∞`, so the lower bound is immediate.
    simp [criticalExponent, h1]
  · have h1d : 1 < d := lt_of_le_of_ne hd (by simpa [eq_comm] using h1)
    rw [criticalExponent_eq_div_of_ne_one h1]
    have hden_ne_zero : ((d - 1 : ℕ) : ENNReal) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt h1d).ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hden_ne_zero) (Or.inl (by simp))]
    -- The denominator `d - 1` is bounded above by the numerator `d`.
    rw [one_mul]
    exact_mod_cast Nat.sub_le d 1

/-- The canonical lower-bound witness for the critical Sobolev exponent in positive
dimension. -/
theorem factOneLeCriticalExponent
    (hd : 1 ≤ d) :
    Fact (1 ≤ criticalExponent d) :=
  ⟨one_le_criticalExponent hd⟩

/-- The critical BV Sobolev exponent is at least one when the positive dimension
hypothesis is available as a fact. -/
instance instFactOneLeCriticalExponent [hd : Fact (1 ≤ d)] :
    Fact (1 ≤ criticalExponent d) :=
  factOneLeCriticalExponent hd.out

/-- In dimensions `d > 1`, the critical BV exponent agrees with the coercion
of the nonnegative-real Hölder conjugate of `d`. -/
lemma criticalExponent_eq_coe_conjExponent
    (h1d : 1 < d) :
    criticalExponent d = (NNReal.conjExponent d : ENNReal) := by
  have hd_ne_one : d ≠ 1 := Nat.ne_of_gt h1d
  have hsub_ne_zero : ((d - 1 : ℕ) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt h1d).ne'
  -- Normalize the branch definition once, then compare it to the explicit NNReal conjugate
  -- exponent formula `d / (d - 1)`.
  calc
    criticalExponent d = (d : ENNReal) / ((d - 1 : ℕ) : ENNReal) :=
      criticalExponent_eq_div_of_ne_one hd_ne_one
    _ = ((((d : ℝ≥0) / ((d - 1 : ℕ) : ℝ≥0)) : ℝ≥0) : ENNReal) := by
          simpa using (ENNReal.coe_div (p := (d : ℝ≥0)) hsub_ne_zero).symm
    _ = (NNReal.conjExponent d : ENNReal) := by
          simp [NNReal.conjExponent]

/-- In dimension greater than one, the real critical Sobolev exponent is the Hölder
conjugate of the dimension. -/
lemma criticalExponent_toReal_holderConjugate
    (h1d : 1 < d) :
    ((d : ENNReal).toReal).HolderConjugate ((criticalExponent d).toReal) := by
  have hd : (1 : ℝ≥0) < d := by exact_mod_cast h1d
  rw [criticalExponent_eq_coe_conjExponent h1d]
  simpa using (NNReal.HolderConjugate.conjExponent hd).coe

/-- In dimension greater than one, the critical Sobolev exponent and the dimension
form a Hölder conjugate pair in `ENNReal`. -/
lemma criticalExponent_holderConjugate
    (h1d : 1 < d) :
    (criticalExponent d).HolderConjugate (d : ENNReal) :=
  ENNReal.HolderConjugate.of_toReal (criticalExponent_toReal_holderConjugate h1d).symm

/-- On a domain with bounded BV extension, an ambient derivative-integral estimate
for smooth compactly supported functions gives a uniform `eLpNorm` bound on each
zero-centered BV closed ball at the same exponent. -/
lemma closedBall_eLpNormBound_of_ambient_smoothEstimate
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω] (p : ENNReal) (Cs : ℝ≥0)
    (hsmooth : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      MeasureTheory.eLpNorm φ p MeasureTheory.volume ≤ (Cs : ENNReal) *
        ENNReal.ofReal (∫ x, ‖fderiv ℝ φ x‖ ∂MeasureTheory.volume))
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
      MeasureTheory.eLpNorm u.toL1 p (domainMeasure Ω) ≤ ENNReal.ofReal C := by
  obtain ⟨Ce, hCe, hrec⟩ := BV.exists_smooth_compactSupport_recovery_seq (Ω := Ω)
  let C : ℝ := (Cs : ℝ) * (Ce * max R 0)
  refine ⟨C, by positivity, ?_⟩
  intro u hu
  obtain ⟨φ, hφ⟩ := hrec u
  have huR : ‖u‖ ≤ max R 0 :=
    (show ‖u‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hu).trans (le_max_left _ _)
  have hlim := BV.tendstoInMeasure_of_reciprocal_l1Error u φ
    (fun n ↦ (hφ n).1) (fun n ↦ (hφ n).2.2.1)
  have hbound (n : ℕ) : MeasureTheory.eLpNorm (φ n) p (domainMeasure Ω) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ MeasureTheory.eLpNorm (φ n) p MeasureTheory.volume :=
        MeasureTheory.eLpNorm_mono_measure _ (domainMeasure_le_volume Ω)
      _ ≤ (Cs : ENNReal) * ENNReal.ofReal (∫ x, ‖fderiv ℝ (φ n) x‖ ∂MeasureTheory.volume) :=
        hsmooth (φ n) (hφ n).1 (hφ n).2.1
      _ ≤ (Cs : ENNReal) * ENNReal.ofReal (Ce * max R 0) := by
        gcongr
        exact (hφ n).2.2.2.trans (mul_le_mul_of_nonneg_left huR hCe)
      _ = ENNReal.ofReal C := by
        simp only [C, ENNReal.ofReal_mul Cs.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact MeasureTheory.eLpNorm_le_of_tendstoInMeasure
    (Filter.Eventually.of_forall hbound) hlim (fun n ↦ (hφ n).1.continuous.aestronglyMeasurable)

/-- In dimensions `d > 1`, every zero-centered BV closed ball on a bounded
finite-measure domain with bounded BV extension has a uniform `eLpNorm` bound
at the critical Sobolev exponent. -/
theorem criticalClosedBall_exactBound
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
      MeasureTheory.eLpNorm u.toL1 (criticalExponent d) (domainMeasure Ω) ≤ ENNReal.ofReal C := by
  let _ := hΩ
  let q : ℝ≥0 := NNReal.conjExponent d
  apply closedBall_eLpNormBound_of_ambient_smoothEstimate (criticalExponent d)
    (MeasureTheory.eLpNormLESNormFDerivOneConst
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))) q) ?_ R
  intro φ hs hc
  have hs1 : ContDiff ℝ 1 φ := hs.of_le (by simp)
  have hdq : NNReal.HolderConjugate d q :=
    NNReal.HolderConjugate.conjExponent (by exact_mod_cast h1d)
  have hdq' : NNReal.HolderConjugate (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) q := by
    simpa using hdq
  have hdi : MeasureTheory.Integrable (fderiv ℝ φ) MeasureTheory.volume :=
    (hs1.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  rw [criticalExponent_eq_coe_conjExponent h1d]
  have h := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one
    (μ := MeasureTheory.volume) (u := φ) hs1 hc hdq'
  rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm hdi.aestronglyMeasurable,
    ← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm hdi] at h
  exact h

/-- In dimensions `d > 1`, the underlying `L¹` representative of a BV element
on a bounded finite-measure domain with bounded BV extension belongs to `Lᵖ`
at the critical Sobolev exponent. -/
theorem criticalExponentEstimate
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (u : BV Ω) :
    MeasureTheory.MemLp u.toL1 (criticalExponent d) (domainMeasure Ω) := by
  -- Package the exact-exponent bound by placing `u` in the BV closed ball of radius `‖u‖`.
  rcases criticalClosedBall_exactBound (d := d) (Ω := Ω) h1d hΩ ‖u‖ with ⟨C, _, hC⟩
  rw [MeasureTheory.memLp_iff]
  have hu_ball : u ∈ Metric.closedBall (0 : BV Ω) ‖u‖ := by
    -- The center is `0`, so closed-ball membership is exactly the tautological norm bound.
    simp [Metric.mem_closedBall, dist_zero_right]
  exact lt_of_le_of_lt (hC hu_ball) ENNReal.ofReal_lt_top

/-- On the Euclidean line, the essential supremum of a smooth compactly supported
function is bounded by the ambient integral of its Fréchet derivative norm. -/
private lemma smoothCompactSupport_endpointELpNormBound
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MeasureTheory.eLpNorm φ ⊤ MeasureTheory.volume ≤
      ENNReal.ofReal (∫ x, ‖fderiv ℝ φ x‖ ∂MeasureTheory.volume) := by
  let b := OrthonormalBasis.singleton (Fin 1) ℝ
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := b.repr
  let g : ℝ → ℝ := fun t ↦ φ (e t)
  have hgs : ContDiff ℝ 1 g := (hs.of_le (by simp)).comp e.toContinuousLinearEquiv.contDiff
  have hgc : HasCompactSupport g := hc.comp_homeomorph e.toHomeomorph
  have hdi : MeasureTheory.Integrable (fderiv ℝ φ) MeasureTheory.volume :=
    ((hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
      (hc.fderiv ℝ)
  have hder (y : ℝ) : deriv g y = fderiv ℝ φ (e y) (e 1) := by
    have hin : HasDerivAt (fun t : ℝ ↦ e t) (e 1) y :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasDerivAt
    exact ((hs.differentiable (by simp) (e y)).hasFDerivAt.comp_hasDerivAt y hin).deriv
  have hnorm (y : ℝ) : ‖deriv g y‖ₑ ≤ ‖fderiv ℝ φ (e y)‖ₑ := by
    rw [hder]
    simpa only [e.enorm_map, enorm_one, mul_one] using
      (ContinuousLinearMap.le_opENorm (fderiv ℝ φ (e y)) (e 1))
  rw [MeasureTheory.eLpNorm_exponent_top hs.continuous.aestronglyMeasurable]
  apply MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound
  apply Filter.Eventually.of_forall
  intro x
  have hpt := HasCompactSupport.enorm_le_lintegral_Ici_deriv hgs hgc (e.symm x)
  calc
    ‖φ x‖ₑ = ‖g (e.symm x)‖ₑ := by simp [g]
    _ ≤ ∫⁻ y in Set.Iic (e.symm x), ‖deriv g y‖ₑ := hpt
    _ ≤ ∫⁻ y, ‖deriv g y‖ₑ := by
      simpa only [MeasureTheory.Measure.restrict_univ] using
        (MeasureTheory.lintegral_mono_set (f := fun y ↦ ‖deriv g y‖ₑ) (μ := MeasureTheory.volume)
          (Set.subset_univ (Set.Iic (e.symm x))))
    _ ≤ ∫⁻ y, ‖fderiv ℝ φ (e y)‖ₑ := MeasureTheory.lintegral_mono hnorm
    _ = ∫⁻ z, ‖fderiv ℝ φ z‖ₑ := by
      exact b.measurePreserving_repr.lintegral_comp
        ((hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero).enorm.measurable
    _ = ENNReal.ofReal (∫ x, ‖fderiv ℝ φ x‖ ∂MeasureTheory.volume) :=
      (MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm hdi).symm

/-- On a bounded finite-measure open domain of the Euclidean line with bounded BV
extension, the `L∞` seminorm is uniformly bounded on each zero-centered BV closed ball. -/
theorem endpointClosedBall_eLpNormBound
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
      MeasureTheory.eLpNorm u.toL1 ⊤ (domainMeasure Ω) ≤ ENNReal.ofReal C := by
  let _ := hΩ
  apply closedBall_eLpNormBound_of_ambient_smoothEstimate ⊤ 1 ?_ R
  intro φ hs hc
  simpa only [ENNReal.coe_one, one_mul] using smoothCompactSupport_endpointELpNormBound hs hc

/-- On a bounded finite-measure open domain of the Euclidean line with bounded BV
extension, each zero-centered BV closed ball has a common almost-everywhere norm bound. -/
theorem endpointClosedBall_aeBound
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω] (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
      ∀ᵐ x ∂domainMeasure Ω, ‖u.toL1 x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := endpointClosedBall_eLpNormBound hΩ R
  refine ⟨C, hC, ?_⟩
  intro u hu
  have hb := hbound hu
  rw [MeasureTheory.eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable u.toL1)] at hb
  filter_upwards [MeasureTheory.enorm_ae_le_eLpNormEssSup u.toL1 (domainMeasure Ω)] with x hx
  have hx' : ENNReal.ofReal ‖u.toL1 x‖ ≤ ENNReal.ofReal C := by
    simpa only [ofReal_norm] using hx.trans hb
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hx'

/-- The underlying `L¹` representative of a BV element on a bounded finite-measure
open domain of the Euclidean line with bounded BV extension belongs to `L∞`. -/
theorem endpointExponentEstimate
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (u : BV Ω) :
    MeasureTheory.MemLp u.toL1 ⊤ (domainMeasure Ω) := by
  -- Package the endpoint a.e. bound by placing `u` in the BV closed ball of radius `‖u‖`.
  rcases endpointClosedBall_aeBound (Ω := Ω) hΩ ‖u‖ with ⟨C, _, hC⟩
  have hu_ball : u ∈ Metric.closedBall (0 : BV Ω) ‖u‖ := by
    -- The center is `0`, so closed-ball membership is exactly the tautological norm bound.
    simp [Metric.mem_closedBall, dist_zero_right]
  exact
    MeasureTheory.memLp_top_of_bound
      ((MeasureTheory.Lp.memLp u.toL1).aestronglyMeasurable) C (hC hu_ball)

end BVCompactness

end VariationalRegularization
