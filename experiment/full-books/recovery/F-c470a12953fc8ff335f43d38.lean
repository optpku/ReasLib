import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_16
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c470a12953fc8ff335f43d38



-- Declarations for this item will be appended below by the statement pipeline.

open Filter
open scoped Topology

/- Lemma 13.16 lies in the domain of infinite products of real sequences.
The owner abstraction is mathlib's `HasProd`/`Multipliable` API for infinite products.

Source/core/bridge triage:
- `source-facing`: the textbook partial products `∏ n ∈ Finset.range (m + 1), (1 - b n)`;
- `core/canonical`: mathlib's `range m` partial-product owner used by
  `HasProd.tendsto_prod_nat` and `Multipliable.tendsto_prod_tprod_nat`;
- `bridge/view`: the index shift from `range m` to `range (m + 1)`, together with the
  logarithmic comparison between `∑ b n` and `∑ log (1 - b n)`.

Relevant owner sampling in this domain:
- `HasProd.tendsto_prod_nat`;
- `Multipliable.tendsto_prod_tprod_nat`;
- `Real.multipliable_one_add_of_summable`;
- `Real.multipliable_of_summable_log'`.

Accordingly, the numbered theorem below keeps the textbook `range (m + 1)` surface, while the
`range m` formulation is kept only as a bridge to the canonical infinite-product API. -/

/-  Helper for Lemma 13.16: the finite partial products are bounded above by the exponential of
the negated partial sums. -/

lemma recovered_0
    {b : ℕ → ℝ} (hb_lt_one : ∀ n, b n < 1) (m : ℕ) :
    ∏ n ∈ Finset.range m, (1 - b n) ≤ Real.exp (-∑ n ∈ Finset.range m, b n) := by
  first
  | exact _root_.prod_one_sub_le_exp_neg_sum_range
  | exact _root_.prod_one_sub_le_exp_neg_sum_range (b := b) (hb_lt_one := hb_lt_one) (m := m)
  | solve | apply _root_.prod_one_sub_le_exp_neg_sum_range <;> assumption

#print axioms recovered_0

lemma recovered_1
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1)
    (h_summable : Summable b) :
    ∏' n, (1 - b n) ≠ 0 := by
  first
  | exact _root_.tprod_one_sub_ne_zero_of_summable
  | exact _root_.tprod_one_sub_ne_zero_of_summable (b := b) (hb_nonneg := hb_nonneg) (hb_lt_one := hb_lt_one) (h_summable := h_summable)
  | solve | apply _root_.tprod_one_sub_ne_zero_of_summable <;> assumption

#print axioms recovered_1

lemma recovered_2
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1)
    (h_summable : Summable b) :
    ¬ Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) := by
  first
  | exact _root_.summable_prod_one_sub_not_tendsto_zero_range
  | exact _root_.summable_prod_one_sub_not_tendsto_zero_range (b := b) (hb_nonneg := hb_nonneg) (hb_lt_one := hb_lt_one) (h_summable := h_summable)
  | solve | apply _root_.summable_prod_one_sub_not_tendsto_zero_range <;> assumption

#print axioms recovered_2

theorem recovered_3
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1) :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) ↔
      ¬ Summable b := by
  first
  | exact _root_.prod_one_sub_tendsto_zero_iff_not_summable_range
  | exact _root_.prod_one_sub_tendsto_zero_iff_not_summable_range (b := b) (hb_nonneg := hb_nonneg) (hb_lt_one := hb_lt_one)
  | solve | apply _root_.prod_one_sub_tendsto_zero_iff_not_summable_range <;> assumption

#print axioms recovered_3

theorem recovered_4 {b : ℕ → ℝ} :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range (m + 1), (1 - b n)) atTop (𝓝 0) ↔
      Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) := by
  first
  | exact _root_.tendsto_prod_one_sub_range_add_one_iff
  | exact _root_.tendsto_prod_one_sub_range_add_one_iff (b := b)
  | solve | apply _root_.tendsto_prod_one_sub_range_add_one_iff <;> assumption

#print axioms recovered_4

theorem recovered_5
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 0 ≤ b n) (hb_lt_one : ∀ n, b n < 1) :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range (m + 1), (1 - b n)) atTop (𝓝 0) ↔
      ¬ Summable b := by
  first
  | exact _root_.prod_one_sub_tendsto_zero_iff_not_summable
  | exact _root_.prod_one_sub_tendsto_zero_iff_not_summable (b := b) (hb_nonneg := hb_nonneg) (hb_lt_one := hb_lt_one)
  | solve | apply _root_.prod_one_sub_tendsto_zero_iff_not_summable <;> assumption

#print axioms recovered_5



end Recovery_F_c470a12953fc8ff335f43d38
