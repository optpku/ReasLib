/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs

/-!
# Search intervals on the nonnegative ray

A search interval, also called an interval of uncertainty, is a closed real
interval contained in the nonnegative ray and containing a designated minimizer
of the line profile over that ray. The accompanying lemmas recover the
optimality, membership, and containment conditions individually.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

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
