module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic


public import ReasLib.Order.Median

@[expose] public section

/- Definition 3.13: `median_set A` is the set of real numbers `β` such that at least half of the
elements of the finite nonempty set `A` lie below `β` and at least half lie above `β`. -/
#check (median_set : Finset ℝ → Set ℝ)

/- Definition 3.13: the median set of the empty finite set is empty. -/
#check (median_set_empty : median_set (∅ : Finset ℝ) = ∅)

/- Definition 3.13: for a nonempty finite set, `median_set A` is exactly the intersection of the
two defining counting conditions. -/
#check (median_set_eq_inter_of_nonempty :
  ∀ {A : Finset ℝ}, A.Nonempty →
    median_set A =
      {β | A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card} ∩
        {β | A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card})

/- Definition 3.13: for a nonempty finite set, membership in `median_set A` means satisfying the
two median-count inequalities. -/
#check (mem_median_set_iff_of_nonempty :
  ∀ {A : Finset ℝ}, A.Nonempty → ∀ {β : ℝ},
    β ∈ median_set A ↔
      A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card ∧
        A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card)

/- Definition 3.13: membership in `median_set A` is equivalent to `A` being nonempty together
with the two median-count inequalities. -/
#check (mem_median_set_iff :
  ∀ {A : Finset ℝ} {β : ℝ},
    β ∈ median_set A ↔
      A.Nonempty ∧
        A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card ∧
          A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card)

/- Definition 3.13: for a strictly increasing odd tuple, the median set is the singleton
containing the middle entry. -/
#check (median_set_eq_singleton_of_strictMono_odd :
  ∀ (m : ℕ) (a : Fin (2 * m + 1) → ℝ), StrictMono a →
    median_set (Finset.univ.image a) = ({a (Fin.ofNat (2 * m + 1) m)} : Set ℝ))

/- Definition 3.13: for a strictly increasing even tuple, the median set is the closed interval
between the two middle entries. -/
#check (median_set_eq_Icc_of_strictMono_even :
  ∀ (m : ℕ) (a : Fin (2 * (m + 1)) → ℝ), StrictMono a →
    median_set (Finset.univ.image a) =
      Set.Icc (a (Fin.ofNat (2 * (m + 1)) m)) (a (Fin.ofNat (2 * (m + 1)) (m + 1))))
