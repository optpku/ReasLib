module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Real.Archimedean

/-- If every value of a real sequence is nonnegative, then its limsup along
`Filter.atTop` is nonnegative. -/
public lemma limsup_nonneg_of_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    0 ≤ Filter.limsup u Filter.atTop := by
  classical
  by_cases hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u
  ·
    have hfreq : ∃ᶠ n in Filter.atTop, (0 : ℝ) ≤ u n :=
      Filter.Frequently.of_forall hu
    exact Filter.le_limsup_of_frequently_le (f := Filter.atTop) (u := u) hfreq hbounded
  ·
    have hset_empty :
        {a : ℝ | ∀ᶠ n in Filter.atTop, u n ≤ a} = ∅ := by
      ext a
      constructor
      · intro ha
        exact (hbounded ⟨a, ha⟩).elim
      · intro ha
        cases ha
    rw [Filter.limsup_eq, hset_empty, Real.sInf_empty]
