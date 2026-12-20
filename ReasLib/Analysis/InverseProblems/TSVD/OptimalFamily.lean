/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Objective
public import ReasLib.Optimization.Optimality.OptimalFamily

/-!
# Eventually optimal TSVD indices for expected GCV

A truncation-index family is eventually optimal when, for all sufficiently large
sample sizes, its index belongs to the set where the GCV denominator is valid
and minimizes the expected GCV objective on that set. A family that is admissible
and minimizes at every sample size satisfies this eventual condition.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

namespace TsvdGcv

open scoped TsvdEstimation.Notation

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A TSVD truncation-index family `mV` is eventually GCV-optimal when, for all
sufficiently large `n`, the selected index `mV n` lies in the denominator-valid
admissible set and minimizes the concrete TSVD expected GCV objective there. -/
@[expose] def IsOptimalFamilyEventually
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (mV : ℕ → ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop,
    mV n ∈ gcvAdmissibleIndexSet n ∧
      IsMinOn (expectedObjective μ K R fTrue η n) (gcvAdmissibleIndexSet n) (mV n)

/-- The defining eventual-membership and minimality characterization of
`IsOptimalFamilyEventually`. -/
@[simp] theorem isOptimalFamilyEventually_iff
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (mV : ℕ → ℕ) :
    IsOptimalFamilyEventually μ K R fTrue η mV ↔
      ∀ᶠ n in Filter.atTop,
        mV n ∈ gcvAdmissibleIndexSet n ∧
          IsMinOn (expectedObjective μ K R fTrue η n) (gcvAdmissibleIndexSet n) (mV n) :=
  Iff.rfl

/-- An eventually GCV-optimal family is eventually denominator-valid. -/
theorem IsOptimalFamilyEventually.eventually_mem
    {μ : MeasureTheory.Measure Ω}
    {K : ℕ → H →L[ℝ] F}
    {R : ℕ → ℕ → F →L[ℝ] H}
    {fTrue : H} {η : ℕ → Ω → F}
    {mV : ℕ → ℕ}
    (h : IsOptimalFamilyEventually μ K R fTrue η mV) :
    ∀ᶠ n in Filter.atTop, mV n ∈ gcvAdmissibleIndexSet n :=
  h.mono fun _ hn ↦ hn.1

/-- An eventually GCV-optimal family eventually minimizes the concrete TSVD
expected GCV objective on the denominator-valid admissible set. -/
theorem IsOptimalFamilyEventually.eventually_isMinOn
    {μ : MeasureTheory.Measure Ω}
    {K : ℕ → H →L[ℝ] F}
    {R : ℕ → ℕ → F →L[ℝ] H}
    {fTrue : H} {η : ℕ → Ω → F}
    {mV : ℕ → ℕ}
    (h : IsOptimalFamilyEventually μ K R fTrue η mV) :
    ∀ᶠ n in Filter.atTop,
      IsMinOn (expectedObjective μ K R fTrue η n) (gcvAdmissibleIndexSet n) (mV n) :=
  h.mono fun _ hn ↦ hn.2

/-- A pointwise GCV-optimal family on `gcvAdmissibleIndexSet` is eventually
GCV-optimal once the source admissibility is supplied explicitly. -/
theorem IsOptimalFamilyEventually.of_forall
    {μ : MeasureTheory.Measure Ω}
    {K : ℕ → H →L[ℝ] F}
    {R : ℕ → ℕ → F →L[ℝ] H}
    {fTrue : H} {η : ℕ → Ω → F}
    {mV : ℕ → ℕ}
    (h_mem : ∀ n, mV n ∈ gcvAdmissibleIndexSet n)
    (h_opt :
      ParameterChoice.IsOptimalParameterFamily
        (expectedObjective μ K R fTrue η)
        gcvAdmissibleIndexSet
        mV) :
    IsOptimalFamilyEventually μ K R fTrue η mV := by
  have h_opt' :
      ∀ n,
        IsMinOn
          (expectedObjective μ K R fTrue η n)
          (gcvAdmissibleIndexSet n)
          (mV n) :=
    (ParameterChoice.isOptimalParameterFamily_iff
      (expectedObjective μ K R fTrue η)
      gcvAdmissibleIndexSet
      mV).1 h_opt
  exact Filter.Eventually.of_forall fun n ↦ ⟨h_mem n, h_opt' n⟩


/-- An eventually GCV-optimal cutoff family eventually lies in the TSVD admissible
set and satisfies the denominator condition `mV n < n`. -/
theorem IsOptimalFamilyEventually.eventually_admissible
    {μ : MeasureTheory.Measure Ω}
    {K : ℕ → H →L[ℝ] F}
    {Rtsvd : ℕ → ℕ → F →L[ℝ] H}
    {fTrue : H} {η : ℕ → Ω → F} {mV : ℕ → ℕ}
    (h : IsOptimalFamilyEventually μ K Rtsvd fTrue η mV) :
    ∀ᶠ n in Filter.atTop, mV n ∈ 𝒵(n) ∧ mV n < n :=
  h.eventually_mem.mono fun n hn ↦ (mem_gcvAdmissibleIndexSet_iff n (mV n)).mp hn

end

end TsvdGcv
