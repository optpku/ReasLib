/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.OptimalFamily

/-!
# Eventually optimal truncation indices for expected TSVD GCV

At sufficiently large sample sizes, the chosen truncation index must lie in
the denominator-valid admissible set and minimize the expected GCV objective
on that set.
-/

universe u v w

/- vogel | Chap07.Theorem_7_30 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_30.OptimalFamily

A TSVD truncation-index family `mV` is eventually GCV-optimal when, for all
sufficiently large `n`, the selected index `mV n` lies in the denominator-valid
admissible set and minimizes the concrete TSVD expected GCV objective there.
-/
#check (@_root_.TsvdGcv.IsOptimalFamilyEventually :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F],
    MeasureTheory.Measure Ω → (ℕ → H →L[ℝ] F) → (ℕ → ℕ → F →L[ℝ] H) →
      H → (ℕ → Ω → F) → (ℕ → ℕ) → Prop)

/- The defining eventual-membership and minimality characterization of
`IsOptimalFamilyEventually`. -/
#check (@_root_.TsvdGcv.isOptimalFamilyEventually_iff :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) (mV : ℕ → ℕ),
    TsvdGcv.IsOptimalFamilyEventually μ K R fTrue η mV ↔
      ∀ᶠ n in Filter.atTop,
        mV n ∈ TsvdGcv.gcvAdmissibleIndexSet n ∧
          IsMinOn (TsvdGcv.expectedObjective μ K R fTrue η n)
            (TsvdGcv.gcvAdmissibleIndexSet n) (mV n))

/- An eventually GCV-optimal family is eventually denominator-valid. -/
#check (@_root_.TsvdGcv.IsOptimalFamilyEventually.eventually_mem :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : MeasureTheory.Measure Ω} {K : ℕ → H →L[ℝ] F} {R : ℕ → ℕ → F →L[ℝ] H}
    {fTrue : H} {η : ℕ → Ω → F} {mV : ℕ → ℕ},
    TsvdGcv.IsOptimalFamilyEventually μ K R fTrue η mV →
    ∀ᶠ n in Filter.atTop, mV n ∈ TsvdGcv.gcvAdmissibleIndexSet n)

/- An eventually GCV-optimal family eventually minimizes the concrete TSVD
expected GCV objective on the denominator-valid admissible set. -/
#check (@_root_.TsvdGcv.IsOptimalFamilyEventually.eventually_isMinOn :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : MeasureTheory.Measure Ω} {K : ℕ → H →L[ℝ] F} {R : ℕ → ℕ → F →L[ℝ] H}
    {fTrue : H} {η : ℕ → Ω → F} {mV : ℕ → ℕ},
    TsvdGcv.IsOptimalFamilyEventually μ K R fTrue η mV →
    ∀ᶠ n in Filter.atTop,
      IsMinOn (TsvdGcv.expectedObjective μ K R fTrue η n)
        (TsvdGcv.gcvAdmissibleIndexSet n) (mV n))

/- A pointwise GCV-optimal family is eventually GCV-optimal when it belongs
to `gcvAdmissibleIndexSet n` at every sample size `n`. -/
#check (@_root_.TsvdGcv.IsOptimalFamilyEventually.of_forall :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : MeasureTheory.Measure Ω} {K : ℕ → H →L[ℝ] F} {R : ℕ → ℕ → F →L[ℝ] H}
    {fTrue : H} {η : ℕ → Ω → F} {mV : ℕ → ℕ},
    (∀ n, mV n ∈ TsvdGcv.gcvAdmissibleIndexSet n) →
    ParameterChoice.IsOptimalParameterFamily
      (TsvdGcv.expectedObjective μ K R fTrue η) TsvdGcv.gcvAdmissibleIndexSet mV →
    TsvdGcv.IsOptimalFamilyEventually μ K R fTrue η mV)
