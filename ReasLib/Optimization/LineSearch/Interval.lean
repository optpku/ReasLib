module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs

public section

namespace LineSearch

/-- For minimizing a real objective `φ` over the nonnegative ray, the closed interval
`Set.Icc a b` is a search interval, or interval of uncertainty, if `αStar` minimizes `φ`
on that ray, belongs to the interval, and the interval lies in the ray. -/
@[expose] def IsSearchInterval (φ : ℝ → ℝ) (αStar a b : ℝ) : Prop :=
  IsMinOn φ (Set.Ici 0) αStar ∧
    αStar ∈ Set.Icc a b ∧
    Set.Icc a b ⊆ Set.Ici (0 : ℝ)

/-- A closed interval is a search interval exactly when the designated minimizer
minimizes the objective on the nonnegative ray, belongs to the interval, and the
interval lies in that ray. -/
theorem isSearchInterval_iff {φ : ℝ → ℝ} {αStar a b : ℝ} :
    IsSearchInterval φ αStar a b ↔
      IsMinOn φ (Set.Ici 0) αStar ∧
        αStar ∈ Set.Icc a b ∧
        Set.Icc a b ⊆ Set.Ici (0 : ℝ) :=
  Iff.rfl

/-- The designated minimizer of a search interval minimizes the objective over the nonnegative
ray. -/
theorem IsSearchInterval.isMinOn {φ : ℝ → ℝ} {αStar a b : ℝ}
    (h_search : IsSearchInterval φ αStar a b) :
    IsMinOn φ (Set.Ici 0) αStar :=
  h_search.1

/-- The designated minimizer of a search interval belongs to its underlying closed interval. -/
theorem IsSearchInterval.mem_Icc {φ : ℝ → ℝ} {αStar a b : ℝ}
    (h_search : IsSearchInterval φ αStar a b) :
    αStar ∈ Set.Icc a b :=
  h_search.2.1

/-- The closed interval of a search interval lies in the nonnegative ray. -/
theorem IsSearchInterval.subset_nonneg {φ : ℝ → ℝ} {αStar a b : ℝ}
    (h_search : IsSearchInterval φ αStar a b) :
    Set.Icc a b ⊆ Set.Ici (0 : ℝ) :=
  h_search.2.2

end LineSearch
