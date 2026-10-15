import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8034a7bb56bc14dd9e79a1f8

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name











-- Declarations for this item will be appended below by the statement pipeline.

section

/- Definition 3.13 is `source-facing` at the finite-set median set itself. There is no earlier
chapter owner or mathlib owner for this exact notion, so the public root stays `median_set A :
Set ℝ`. The pointwise notion of being a median is expressed directly by membership
`β ∈ median_set A`, and the middle tuple indices below are represented by canonical `Fin.ofNat`
terms rather than local wrapper definitions. -/

/-  Definition 3.13: `median_set A` is the set of real numbers `β`
such that at least half of the elements of the finite nonempty set `A` lie below `β` and at least
half lie above `β`. -/

def recovered_0 (A : Finset ℝ) : Set ℝ :=
  if A.Nonempty then
    {β | A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card} ∩
      {β | A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card}
  else
    ∅

/-  The median set of the empty finite set is empty. -/

example : @recovered_0 = @_root_.median_set := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 : median_set (∅ : Finset ℝ) = ∅ := by
  first
  | exact _root_.median_set_empty
  | solve | apply _root_.median_set_empty <;> assumption

#print axioms recovered_1

theorem recovered_2 {A : Finset ℝ} (hA : A.Nonempty) :
    median_set A =
      {β | A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card} ∩
        {β | A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card} := by
  first
  | exact _root_.median_set_eq_inter_of_nonempty
  | solve | apply _root_.median_set_eq_inter_of_nonempty <;> assumption

#print axioms recovered_2

theorem recovered_3 {A : Finset ℝ} (hA : A.Nonempty) {β : ℝ} :
    β ∈ median_set A ↔
      A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card ∧
        A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card := by
  first
  | exact _root_.mem_median_set_iff_of_nonempty
  | solve | apply _root_.mem_median_set_iff_of_nonempty <;> assumption

#print axioms recovered_3

@[simp] lemma recovered_4 {A : Finset ℝ} {β : ℝ} :
    β ∈ median_set A ↔
      A.Nonempty ∧
        A.card ≤ 2 * (A.filter (fun a ↦ a ≤ β)).card ∧
          A.card ≤ 2 * (A.filter (fun a ↦ β ≤ a)).card := by
  first
  | exact _root_.mem_median_set_iff
  | solve | apply _root_.mem_median_set_iff <;> assumption

#print axioms recovered_4

private lemma recovered_5 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {i : Fin n} {β : ℝ} (h : a i ≤ β) :
    Finset.image a (Finset.Iic i) ⊆ (Finset.univ.image a).filter (fun x ↦ x ≤ β) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Order.Median.0.imageIic_subset_filter_le")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Order.Median.0.imageIic_subset_filter_le") <;> assumption

#print axioms recovered_5

private lemma recovered_6 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {i : Fin n} {β : ℝ} (h : β ≤ a i) :
    Finset.image a (Finset.Ici i) ⊆ (Finset.univ.image a).filter (fun x ↦ β ≤ x) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Order.Median.0.imageIci_subset_filter_ge")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Order.Median.0.imageIci_subset_filter_ge") <;> assumption

#print axioms recovered_6

private lemma recovered_7 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {i : Fin n} {β : ℝ} (h : β < a i) :
    ((Finset.univ.image a).filter (fun x ↦ x ≤ β)) ⊆ Finset.image a (Finset.Iio i) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Order.Median.0.filterLe_subset_imageIio")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Order.Median.0.filterLe_subset_imageIio") <;> assumption

#print axioms recovered_7

private lemma recovered_8 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {i : Fin n} {β : ℝ} (h : a i < β) :
    ((Finset.univ.image a).filter (fun x ↦ β ≤ x)) ⊆ Finset.image a (Finset.Ioi i) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Order.Median.0.filterGe_subset_imageIoi")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Order.Median.0.filterGe_subset_imageIoi") <;> assumption

#print axioms recovered_8

private lemma recovered_9 {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    (s : Finset (Fin n)) :
    (Finset.image a s).card = s.card := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Order.Median.0.card_image_eq_card_of_strictMono")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Order.Median.0.card_image_eq_card_of_strictMono") <;> assumption

#print axioms recovered_9

theorem recovered_10 (m : ℕ) (a : Fin (2 * m + 1) → ℝ)
    (ha : StrictMono a) :
    median_set (Finset.univ.image a) = ({a (Fin.ofNat (2 * m + 1) m)} : Set ℝ) := by
  first
  | exact _root_.median_set_eq_singleton_of_strictMono_odd
  | solve | apply _root_.median_set_eq_singleton_of_strictMono_odd <;> assumption

#print axioms recovered_10

theorem recovered_11 (m : ℕ) (a : Fin (2 * (m + 1)) → ℝ)
    (ha : StrictMono a) :
    median_set (Finset.univ.image a) =
      Set.Icc (a (Fin.ofNat (2 * (m + 1)) m)) (a (Fin.ofNat (2 * (m + 1)) (m + 1))) := by
  first
  | exact _root_.median_set_eq_Icc_of_strictMono_even
  | solve | apply _root_.median_set_eq_Icc_of_strictMono_even <;> assumption

#print axioms recovered_11
end



end Recovery_F_8034a7bb56bc14dd9e79a1f8
