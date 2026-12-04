/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.Probability.Distributions.Rademacher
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
The identity has mean zero and variance one under this law, and every
real random variable with this law belongs to `L²`.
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

/-- The symmetric two-point law on `ℝ` is the pushforward of the uniform Boolean law under
the sign map `true ↦ 1`, `false ↦ -1`. -/
theorem rademacherRealMeasure_eq_uniformBoolMap :
    rademacherRealMeasure =
      Measure.map (fun b : Bool ↦ if b then (1 : ℝ) else -1)
        (PMF.uniformOnFintype Bool).toMeasure := by
  rw [rademacherRealMeasure, ← map_uniformBool_sign_eq_rademacherMeasure,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext b
  cases b <;> simp

/-- The real-valued Rademacher law is itself a probability measure. -/
instance instIsProbabilityMeasureRademacherRealMeasure :
    IsProbabilityMeasure rademacherRealMeasure :=
  Measure.isProbabilityMeasure_map (measurable_of_countable ((↑) : ℤ → ℝ)).aemeasurable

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
