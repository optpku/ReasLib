module

public import ReasLib.Probability.Distributions.DomainOfAttraction
public import ReasLib.Probability.Distributions.Stable
public import ReasLib.Probability.Distributions.Tail

@[expose] public section

namespace MeasureTheory.ProbabilityMeasure

/-- A real probability law lies in the domain of attraction of a stable law with index `α`
if it lies in the domain of attraction of some broadly stable probability law with that index. -/
def IsInDomainOfAttractionOfStableWithIndex (ν : ProbabilityMeasure ℝ) (α : ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure ℝ, ν ∈ domainOfAttraction μ ∧ IsStableInBroadSenseWithIndex μ α

/-- The necessity criterion for stable attraction states that attraction to a non-Dirac law
forces the absolute-tail ratio criterion for some index in `(0, 2]`. -/
abbrev StableDomainOfAttractionCriterionPartI (μ : ProbabilityMeasure ℝ) : Prop :=
  (∃ ν : ProbabilityMeasure ℝ, μ ∈ domainOfAttraction ν ∧ ∀ x : ℝ, ν ≠ diracProba x) →
    ∃ α : ℝ, α ∈ Set.Ioc (0 : ℝ) 2 ∧ TailCriterion16_29 μ α

/-- The index-two sufficiency criterion states that a non-Dirac law satisfying the absolute-tail
ratio criterion at index two lies in the domain of attraction of a broadly stable law of
index two, the Gaussian case. -/
abbrev StableDomainOfAttractionCriterionPartII (μ : ProbabilityMeasure ℝ) : Prop :=
  (∀ x : ℝ, μ ≠ diracProba x) →
    TailCriterion16_29 μ 2 → IsInDomainOfAttractionOfStableWithIndex μ 2

/-- The characterization for indices in `(0, 2)` states that attraction to a broadly stable law
of the given index is equivalent to the absolute-tail ratio criterion and convergence of the
positive-tail share. -/
abbrev StableDomainOfAttractionCriterionPartIII (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 2 →
    (IsInDomainOfAttractionOfStableWithIndex μ α ↔
      TailCriterion16_29 μ α ∧ PositiveTailShareCriterion16_30 μ)

/-- Any law in the domain of attraction of a stable law with index `α` admits a stable limiting
law of index `α`. -/
theorem IsInDomainOfAttractionOfStableWithIndex.exists_stable_limit
    {ν : ProbabilityMeasure ℝ} {α : ℝ} (hν : IsInDomainOfAttractionOfStableWithIndex ν α) :
    ∃ μ : ProbabilityMeasure ℝ, ν ∈ domainOfAttraction μ ∧ IsStableInBroadSenseWithIndex μ α :=
  hν

end MeasureTheory.ProbabilityMeasure
