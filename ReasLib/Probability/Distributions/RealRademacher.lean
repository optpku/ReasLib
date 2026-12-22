/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
Project credit: https://github.com/optpku/ReasBook
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Authors: ReasLib, lean-stat-learning-theory, Xuanzhi Ren, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Data.Bool.RealSign
public import ReasLib.Probability.Distributions.Rademacher
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.NormNum
public import ReasLib.MeasureTheory.Measure.Measurability
public import ReasLib.Probability.PMF.Uniform

/-!
# The real Rademacher distribution

The real Rademacher law assigns mass one half to each of `-1` and `1`.
It can be obtained from the integer Rademacher law by casting to `ℝ`,
or from the uniform Boolean law by mapping the two values to signs.
Its characteristic function is cosine. The identity has mean zero, second moment one,
and variance one under this law.
Every real random variable with this law is almost surely a sign and belongs to `L²`.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The symmetric Rademacher law on `ℝ`, assigning mass `1 / 2` to each of the values `-1` and
`1`. -/
abbrev rademacherRealMeasure : Measure ℝ :=
  Measure.map ((↑) : ℤ → ℝ) rademacherMeasure

-- Proof sketch: rewrite the real-valued law as the pushforward of the symmetric integer Rademacher law
-- along the integer embedding `ℤ → ℝ`, then apply the singleton formula upstream.
/-- The symmetric `{-1, 1}`-valued law on `ℝ` assigns probability `1 / 2` to the value `1`. -/
theorem rademacherRealMeasure_apply_singleton_one :
    rademacherRealMeasure ({1} : Set ℝ) = 1 / 2 := by
  rw [rademacherRealMeasure,
    Measure.map_apply (measurable_of_countable ((↑) : ℤ → ℝ)) (measurableSet_singleton (1 : ℝ))]
  have hpreimage : ((↑) : ℤ → ℝ) ⁻¹' ({1} : Set ℝ) = ({1} : Set ℤ) := by
    ext z
    simp
  rw [hpreimage]
  exact rademacherMeasure_apply_singleton_one

/-- The real-valued Rademacher law is the equally weighted sum of the
two Dirac masses at `1` and `-1`. -/
theorem rademacherRealMeasure_eq :
    rademacherRealMeasure =
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) +
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) := by
  -- Proof comment: expand the integer-valued law and compute its pushforward under the
  -- cast `ℤ → ℝ` on each Dirac atom.
  have hmeas : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
  rw [rademacherRealMeasure, rademacherMeasure, Measure.map_add _ _ hmeas,
    Measure.map_smul _ hmeas.aemeasurable, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_dirac' hmeas, Measure.map_dirac' hmeas]
  simp

/-- The characteristic function of the Rademacher measure: φ(t) = cos(t).
This follows from: φ(t) = (1/2)e^{it} + (1/2)e^{-it} = cos(t). -/
theorem charFun_rademacherRealMeasure (t : ℝ) : charFun rademacherRealMeasure t = Real.cos t := by
  rw [charFun_apply_real, rademacherRealMeasure_eq, add_comm]
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
  · rw [integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, Complex.ofReal_neg,
      Complex.ofReal_one, neg_mul, mul_neg, mul_one]
    -- Goal: 2⁻¹ • exp(-it) + 2⁻¹ • exp(it) = cos(t) where 2⁻¹ : ℝ
    calc
      (2 : ℝ)⁻¹ • Complex.exp (-(↑t * Complex.I)) + (2 : ℝ)⁻¹ • Complex.exp (↑t * Complex.I)
          = Complex.ofReal ((2 : ℝ)⁻¹) * Complex.exp (-(↑t * Complex.I)) +
              Complex.ofReal ((2 : ℝ)⁻¹) * Complex.exp (↑t * Complex.I) := by
            exact congrArg₂ (fun x y : ℂ => x + y)
              (RCLike.real_smul_eq_coe_mul ((2 : ℝ)⁻¹) (Complex.exp (-(↑t * Complex.I))))
              (RCLike.real_smul_eq_coe_mul ((2 : ℝ)⁻¹) (Complex.exp (↑t * Complex.I)))
      _ = ↑(Real.cos t) := by
        rw [add_comm, ← mul_add]
        -- Use Complex.two_cos: 2 * cos x = exp(x*I) + exp(-x*I)
        rw [Complex.ofReal_inv]
        have h := Complex.two_cos (↑t)
        rw [neg_mul] at h
        rw [← h]
        simp only [Complex.ofReal_ofNat]
        rw [show ((2 : ℂ))⁻¹ * ((2 : ℂ) * Complex.cos ↑t) = Complex.cos ↑t by field_simp]
        exact (Complex.ofReal_cos t).symm
  · exact Integrable.smul_measure (integrable_dirac (by simp : ‖_‖ₑ < ⊤)) (by simp)
  · exact Integrable.smul_measure (integrable_dirac (by simp : ‖_‖ₑ < ⊤)) (by simp)

/-- The symmetric two-point law on `ℝ` is the pushforward of the uniform Boolean law under
the sign map `true ↦ 1`, `false ↦ -1`. -/
theorem rademacherRealMeasure_eq_uniformBoolMap :
    rademacherRealMeasure =
      Measure.map Bool.realSign
        (PMF.uniformOnFintype Bool).toMeasure := by
  rw [rademacherRealMeasure, ← map_uniformBool_sign_eq_rademacherMeasure,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext b
  cases b <;> simp [Bool.realSign]

/-- The real-valued Rademacher law is itself a probability measure. -/
instance instIsProbabilityMeasureRademacherRealMeasure :
    IsProbabilityMeasure rademacherRealMeasure :=
  Measure.isProbabilityMeasure_map (measurable_of_countable ((↑) : ℤ → ℝ)).aemeasurable

/-- The symmetric Rademacher law on `ℝ` as a bundled probability measure. -/
@[expose] def rademacherRealProbMeasure : ProbabilityMeasure ℝ :=
  ⟨rademacherRealMeasure, inferInstance⟩

/-- A real function has the Rademacher law exactly when its pushforward measure is the
symmetric Rademacher measure. The pushforward equality gives almost-everywhere
measurability since the Rademacher measure is neither zero nor a Dirac mass. -/
theorem hasLaw_rademacherRealMeasure_iff_map_eq {P : Measure Ω} {X : Ω → ℝ} :
    HasLaw X rademacherRealMeasure P ↔ P.map X = rademacherRealMeasure := by
  refine ⟨HasLaw.map_eq, fun h ↦ ⟨?_, h⟩⟩
  have hP : P ≠ 0 := by
    intro hP
    rw [hP, Measure.map_zero] at h
    exact IsProbabilityMeasure.ne_zero rademacherRealMeasure h.symm
  by_contra hX
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hX hP] at h
  have hmass := congrArg (fun μ : Measure ℝ ↦ μ ({1} : Set ℝ)) h
  rw [rademacherRealMeasure_apply_singleton_one] at hmass
  by_cases hc : (Classical.ofNonempty : ℝ) = 1 <;>
    simp [Measure.dirac_apply', hc] at hmass <;>
    have hreal := congrArg ENNReal.toReal hmass <;>
    norm_num [ENNReal.toReal_inv] at hreal

/-- A real random variable with the symmetric Rademacher law takes values in
`{1, -1}` almost surely. -/
theorem ae_eq_one_or_neg_one_of_hasLaw_rademacherRealMeasure {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X rademacherRealMeasure P) : ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = -1 := by
  have hmeas : MeasurableSet {x : ℝ | x = 1 ∨ x = -1} :=
    (measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))
  apply (hX.ae_iff hmeas.mem).2
  change ∀ᵐ x ∂rademacherRealMeasure, x = 1 ∨ x = -1
  rw [rademacherRealMeasure_eq, ae_add_measure_iff]
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := ne_of_gt (ENNReal.half_pos (by simp))
  constructor <;> rw [Measure.ae_ennreal_smul_measure_iff hhalf, ae_dirac_iff hmeas] <;> simp

/-- The identity random variable on the real Rademacher law is square
integrable because it is almost surely bounded by `1` in absolute value. -/
private theorem memLp_two_id_rademacherRealMeasure :
    MemLp (id : ℝ → ℝ) 2 rademacherRealMeasure := by
  -- Proof comment: after rewriting the law as a two-atom measure, the sample points are literally
  -- the endpoints `-1` and `1`, so `memLp_of_bounded` applies immediately.
  have hbound : ∀ᵐ x ∂rademacherRealMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [rademacherRealMeasure_eq]
    simp
  exact memLp_of_bounded hbound aestronglyMeasurable_id 2

/-- The identity is integrable under the real Rademacher law. -/
theorem integrable_id_rademacherRealMeasure :
    Integrable (id : ℝ → ℝ) rademacherRealMeasure :=
  memLp_two_id_rademacherRealMeasure.integrable (by norm_num)

/-- The square of the identity is integrable under the real Rademacher law. -/
theorem integrable_sq_rademacherRealMeasure :
    Integrable (fun x : ℝ ↦ x ^ 2) rademacherRealMeasure :=
  memLp_two_id_rademacherRealMeasure.integrable_sq

/-- The real-valued symmetric Rademacher law has mean zero. -/
theorem integral_id_rademacherRealMeasure :
    rademacherRealMeasure[(id : ℝ → ℝ)] = 0 := by
  -- Proof comment: evaluate the integral on the explicit two-point law and cancel the two atoms.
  rw [rademacherRealMeasure_eq]
  have hposDirac : Integrable (id : ℝ → ℝ) (Measure.dirac (1 : ℝ)) := by
    exact integrable_dirac (a := (1 : ℝ)) (f := id) (by norm_num : ‖(1 : ℝ)‖ₑ < ∞)
  have hnegDirac : Integrable (id : ℝ → ℝ) (Measure.dirac (-1 : ℝ)) := by
    exact integrable_dirac (a := (-1 : ℝ)) (f := id) (by norm_num : ‖(-1 : ℝ)‖ₑ < ∞)
  have hpos : Integrable (id : ℝ → ℝ) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := by
    exact hposDirac.smul_measure (by simp)
  have hneg : Integrable (id : ℝ → ℝ) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) := by
    exact hnegDirac.smul_measure (by simp)
  rw [integral_add_measure hpos hneg, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- The real-valued symmetric Rademacher law has variance one. -/
theorem variance_id_rademacherRealMeasure :
    Var[(id : ℝ → ℝ); rademacherRealMeasure] = 1 := by
  -- Proof comment: use the standard variance identity `E[X²] - E[X]²`; the mean is zero and the
  -- second moment of the two-atom law is exactly `1`.
  rw [ProbabilityTheory.variance_eq_sub memLp_two_id_rademacherRealMeasure,
    integral_id_rademacherRealMeasure]
  rw [rademacherRealMeasure_eq]
  change ∫ x : ℝ, x ^ 2 ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ))) - 0 ^ 2 = 1
  have hsqPosDirac : Integrable (fun x : ℝ ↦ x ^ 2) (Measure.dirac (1 : ℝ)) := by
    exact integrable_dirac (a := (1 : ℝ)) (f := fun x : ℝ ↦ x ^ 2)
      (by norm_num : ‖(1 : ℝ) ^ 2‖ₑ < ∞)
  have hsqNegDirac : Integrable (fun x : ℝ ↦ x ^ 2) (Measure.dirac (-1 : ℝ)) := by
    exact integrable_dirac (a := (-1 : ℝ)) (f := fun x : ℝ ↦ x ^ 2)
      (by norm_num : ‖(-1 : ℝ) ^ 2‖ₑ < ∞)
  have hsqPos : Integrable (fun x : ℝ ↦ x ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := by
    exact hsqPosDirac.smul_measure (by simp)
  have hsqNeg : Integrable (fun x : ℝ ↦ x ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) := by
    exact hsqNegDirac.smul_measure (by simp)
  rw [integral_add_measure hsqPos hsqNeg, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- The raw second moment of the real Rademacher law is one. -/
theorem integral_sq_rademacherRealMeasure : ∫ x : ℝ, x ^ 2 ∂rademacherRealMeasure = 1 := by
  have h := variance_id_rademacherRealMeasure
  rw [variance_eq_sub memLp_two_id_rademacherRealMeasure, integral_id_rademacherRealMeasure] at h
  simpa using h

/-- A real random variable with the symmetric Rademacher law has mean zero. -/
theorem integral_eq_zero_of_hasLaw_rademacherRealMeasure {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X rademacherRealMeasure P) : P[X] = 0 :=
  hX.integral_eq.trans integral_id_rademacherRealMeasure

/-- A real random variable with the symmetric Rademacher law has raw second moment one. -/
theorem integral_sq_eq_one_of_hasLaw_rademacherRealMeasure {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X rademacherRealMeasure P) : ∫ ω, X ω ^ 2 ∂P = 1 :=
  (hX.integral_comp (aestronglyMeasurable_id.pow 2)).trans integral_sq_rademacherRealMeasure

/-- A real random variable with the symmetric Rademacher law is square integrable. -/
theorem memLp_two_of_hasLaw_rademacherRealMeasure
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X rademacherRealMeasure P) :
    MemLp X 2 P := by
  -- Proof comment: the law is supported on `{-1, 1}`, so `X` is almost surely bounded by `1`
  -- in absolute value; `memLp_of_bounded` then gives the `L²` bound directly.
  have hbound_law : ∀ᵐ x ∂rademacherRealMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [rademacherRealMeasure_eq]
    simp
  have hmeas : Measurable fun x : ℝ ↦ x ∈ Set.Icc (-1 : ℝ) 1 := measurableSet_Icc.mem
  have hbound : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (-1 : ℝ) 1 := by
    exact (hX.ae_iff hmeas).2 hbound_law
  exact memLp_of_bounded hbound hX.aemeasurable.aestronglyMeasurable 2

end

end ProbabilityTheory
