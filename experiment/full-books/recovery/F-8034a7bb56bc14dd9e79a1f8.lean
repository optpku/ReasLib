import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_13
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Basic
import ReasLib.Order.Median
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8034a7bb56bc14dd9e79a1f8











                                                                               

section

                                                                                              
                                                                                              
                                                                                  
                                                                                               
                                               

                                                                  
                                                                                                 
                      

def recovered_0 (A : Finset ℝ) : Set ℝ :=
  if A.Nonempty then
    {β | A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card} ∩
      {β | A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card}
  else
    ∅

                                                       

example : @recovered_0 = (by first | exact @_root_.median_set | (apply _root_.median_set <;> assumption) | (intros; apply _root_.median_set <;> assumption)) := rfl
#print axioms recovered_0
abbrev median_set (A : Finset ℝ) : Set ℝ :=
  if A.Nonempty then
    {β | A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card} ∩
      {β | A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card}
  else
    ∅

                                                       

@[simp] theorem recovered_1 : median_set (∅ : Finset ℝ) = ∅ := by
  first
  | exact _root_.median_set_empty
  | solve | apply _root_.median_set_empty <;> assumption
  | solve | symm; apply _root_.median_set_empty <;> assumption

#print axioms recovered_1
alias «median_set_empty» := recovered_1

theorem recovered_2 {A : Finset ℝ} (hA : A.Nonempty) :
    median_set A =
      {β | A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card} ∩
        {β | A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card} := by
  first
  | exact _root_.median_set_eq_inter_of_nonempty
  | exact _root_.median_set_eq_inter_of_nonempty (A := A) (hA := hA)
  | solve | apply _root_.median_set_eq_inter_of_nonempty <;> assumption
  | solve | symm; apply _root_.median_set_eq_inter_of_nonempty <;> assumption

#print axioms recovered_2
alias «median_set_eq_inter_of_nonempty» := recovered_2

theorem recovered_3 {A : Finset ℝ} (hA : A.Nonempty) {β : ℝ} :
    β ∈ median_set A ↔
      A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card ∧
        A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card := by
  first
  | exact _root_.mem_median_set_iff_of_nonempty
  | exact _root_.mem_median_set_iff_of_nonempty (A := A) (hA := hA) (β := β)
  | solve | apply _root_.mem_median_set_iff_of_nonempty <;> assumption
  | solve | symm; apply _root_.mem_median_set_iff_of_nonempty <;> assumption

#print axioms recovered_3
alias «mem_median_set_iff_of_nonempty» := recovered_3

@[simp] lemma recovered_4 {A : Finset ℝ} {β : ℝ} :
    β ∈ median_set A ↔
      A.Nonempty ∧
        A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card ∧
          A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card := by
  first
  | exact _root_.mem_median_set_iff
  | exact _root_.mem_median_set_iff (A := A) (β := β)
  | solve | apply _root_.mem_median_set_iff <;> assumption
  | solve | symm; apply _root_.mem_median_set_iff <;> assumption

#print axioms recovered_4
alias «mem_median_set_iff» := recovered_4

private lemma recovered_5 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {i : Fin n} {β : ℝ} (h : a i ≤ β) :
    Finset.image a (Finset.Iic i) ⊆ (Finset.univ.image a).filter (fun x ↦ x ≤ β) := by
  -- Move from a value in the image back to its index, then compare indices via strict monotonicity.
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
  rw [Finset.mem_filter]
  constructor
  · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · exact le_trans ((StrictMono.le_iff_le ha).2 (Finset.mem_Iic.mp hj)) h

/-  If `a : Fin n → ℝ` is strictly monotone and `β ≤ a i`, then the image of `Finset.Ici i`
under `a` is contained in the elements of the full image of `a` that are at least `β`. -/
#print axioms recovered_5
alias «imageIic_subset_filter_le» := recovered_5

private lemma recovered_6 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {i : Fin n} {β : ℝ} (h : β ≤ a i) :
    Finset.image a (Finset.Ici i) ⊆ (Finset.univ.image a).filter (fun x ↦ β ≤ x) := by
  -- The upper median condition uses the same index-to-value comparison,
  -- but in the opposite direction.
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
  rw [Finset.mem_filter]
  constructor
  · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · exact le_trans h ((StrictMono.le_iff_le ha).2 (Finset.mem_Ici.mp hj))

/-  If `a : Fin n → ℝ` is strictly monotone and `β < a i`, then every element of the full image
of `a` that is at most `β` is the image of an index in `Finset.Iio i`. -/
#print axioms recovered_6
alias «imageIci_subset_filter_ge» := recovered_6

private lemma recovered_7 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {i : Fin n} {β : ℝ} (h : β < a i) :
    ((Finset.univ.image a).filter (fun x ↦ x ≤ β)) ⊆ Finset.image a (Finset.Iio i) := by
  -- A value below `a i` must come from an index strictly before `i`.
  intro x hx
  rw [Finset.mem_filter] at hx
  rcases Finset.mem_image.mp hx.1 with ⟨j, -, rfl⟩
  refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
  apply Finset.mem_Iio.mpr
  exact (StrictMono.lt_iff_lt ha).1 (lt_of_le_of_lt hx.2 h)

/-  If `a : Fin n → ℝ` is strictly monotone and `a i < β`, then every element of the full image
of `a` that is at least `β` is the image of an index in `Finset.Ioi i`. -/
#print axioms recovered_7
alias «filterLe_subset_imageIio» := recovered_7

private lemma recovered_8 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {i : Fin n} {β : ℝ} (h : a i < β) :
    ((Finset.univ.image a).filter (fun x ↦ β ≤ x)) ⊆ Finset.image a (Finset.Ioi i) := by
  -- A value above `a i` must come from an index strictly after `i`.
  intro x hx
  rw [Finset.mem_filter] at hx
  rcases Finset.mem_image.mp hx.1 with ⟨j, -, rfl⟩
  refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
  apply Finset.mem_Ioi.mpr
  exact (StrictMono.lt_iff_lt ha).1 (lt_of_lt_of_le h hx.2)

/-  The image of a finite set of indices under a strictly monotone `a : Fin n → ℝ` has the same
cardinality as the original index set. -/
#print axioms recovered_8
alias «filterGe_subset_imageIoi» := recovered_8

private lemma recovered_9 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    (s : Finset (Fin n)) :
    (Finset.image a s).card = s.card := by
  -- Strict monotonicity gives injectivity, so no image points are identified.
  rw [Finset.card_image_of_injective _ ha.injective]

-- Proof sketch: for a strictly increasing tuple of odd length, exactly `m + 1` entries lie below
-- the middle element and exactly `m + 1` entries lie above it, while any other candidate fails
-- one of the two counting inequalities.
/-  The median set of the image of a strictly monotone tuple of odd length `2 * m + 1` is the
singleton containing the middle entry. -/
#print axioms recovered_9
alias «card_image_eq_card_of_strictMono» := recovered_9

theorem recovered_10 (m : ℕ) (a : Fin (2 * m + 1) → ℝ)
    (ha : StrictMono a) :
    median_set (Finset.univ.image a) = ({a (Fin.ofNat (2 * m + 1) m)} : Set ℝ) := by
  first
  | exact _root_.median_set_eq_singleton_of_strictMono_odd
  | exact _root_.median_set_eq_singleton_of_strictMono_odd (m := m) (a := a) (ha := ha)
  | solve | apply _root_.median_set_eq_singleton_of_strictMono_odd <;> assumption
  | solve | symm; apply _root_.median_set_eq_singleton_of_strictMono_odd <;> assumption

#print axioms recovered_10
alias «median_set_eq_singleton_of_strictMono_odd» := recovered_10

theorem recovered_11 (m : ℕ) (a : Fin (2 * (m + 1)) → ℝ)
    (ha : StrictMono a) :
    median_set (Finset.univ.image a) =
      Set.Icc (a (Fin.ofNat (2 * (m + 1)) m)) (a (Fin.ofNat (2 * (m + 1)) (m + 1))) := by
  first
  | exact _root_.median_set_eq_Icc_of_strictMono_even
  | exact _root_.median_set_eq_Icc_of_strictMono_even (m := m) (a := a) (ha := ha)
  | solve | apply _root_.median_set_eq_Icc_of_strictMono_even <;> assumption
  | solve | symm; apply _root_.median_set_eq_Icc_of_strictMono_even <;> assumption

#print axioms recovered_11
alias «median_set_eq_Icc_of_strictMono_even» := recovered_11
end



end Recovery_F_8034a7bb56bc14dd9e79a1f8
