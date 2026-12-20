/-
Integration reference: https://github.com/lsernau/grh-lean
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Products of locally integrable functions with compactly supported fields -/

public section

open Set

namespace MeasureTheory

variable {X E 𝕜 : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {μ : Measure X} {Ω : Set X}

theorem LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
    {f : X → E} (hf : LocallyIntegrableOn f Ω μ) {g : X → 𝕜}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω) :
    Integrable (fun x => g x • f x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((subset_tsupport (fun x => g x • f x)).trans (tsupport_smul_subset_left g f))).mp
  exact (hf.integrableOn_compact_subset hgs hgc).smul_of_top_right
    (hg.memLp_top_of_hasCompactSupport hgc (μ.restrict (tsupport g)))

theorem LocallyIntegrableOn.integrable_smul_right_of_hasCompactSupport
    {f : X → 𝕜} (hf : LocallyIntegrableOn f Ω μ) {g : X → E}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω) :
    Integrable (fun x => f x • g x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((subset_tsupport (fun x => f x • g x)).trans (tsupport_smul_subset_right f g))).mp
  exact (hf.integrableOn_compact_subset hgs hgc).smul_of_top_left
    (hg.memLp_top_of_hasCompactSupport hgc (μ.restrict (tsupport g)))

/-- A smooth or continuous coefficient only needs to be controlled on the
support of the test function. -/
theorem IntegrableOn.mul_test {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {a u φ : X → ℝ} (hu : IntegrableOn u (tsupport φ) μ)
    (ha : ContinuousOn a (tsupport φ)) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun y => a y * u y * φ y) μ := by
  have hi := (IntegrableOn.continuousOn_mul ha hu hc).mul_continuousOn hφ.continuousOn hc
  exact (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right (fun y => a y * u y) φ).trans (subset_tsupport _))).mp hi


theorem LocallyIntegrable.mul_test [T2Space X] {a u φ : X → ℝ}
    (hu : LocallyIntegrable u μ) (ha : ContinuousOn a Ω)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun y => a y * u y * φ y) μ :=
  (hu.integrableOn_isCompact hc).mul_test (ha.mono hs) hφ hc

end MeasureTheory

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] {K : Set X}
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
  [IsFiniteMeasureOnCompacts ν] {f : X → E}

/-- A continuous function f from a Hausdorff space to a normed group is integrable on a compact
set K, for a measure ν finite on compact sets. Continuity is proved automatically by
default. -/
lemma IsCompact.integrableOn [T2Space X] (k : IsCompact K) (f : X → E)
    (c : Continuous f := by fun_prop) : IntegrableOn f K ν := c.continuousOn.integrableOn_compact k

/-- A continuous function f of compact support with values in a normed group is integrable, for
a measure ν finite on compact sets. Continuity is proved automatically by default. -/
lemma HasCompactSupport.integrable (k : HasCompactSupport f) (c : Continuous f := by fun_prop) :
    Integrable f ν := c.integrable_of_hasCompactSupport k

/-- A continuous function from a compact space X to a normed group is integrable for every finite
Borel measure ν on X. -/
lemma integrable_of_compactSpace [CompactSpace X] (c : Continuous f := by
  fun_prop (disch := simp)) : Integrable f ν := HasCompactSupport.integrable (.of_compactSpace _) c
