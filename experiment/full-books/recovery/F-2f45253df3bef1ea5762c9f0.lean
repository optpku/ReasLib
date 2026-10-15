import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section06
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2f45253df3bef1ea5762c9f0



open scoped Topology
open scoped Interval

section Chap03
section Section06

/-  Helper for Theorem 3.6: uniform convergence on `Set.Icc` gives a uniform bound on `Set.uIoc`. -/

lemma recovered_0
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.uIoc a b, ‖fseq n x - f x‖ ≤ ε := by
  first
  | exact _root_.helperForTheorem_3_6_eventually_norm_sub_le_on_uIoc
  | solve | apply _root_.helperForTheorem_3_6_eventually_norm_sub_le_on_uIoc <;> assumption

#print axioms recovered_0

lemma recovered_1
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIoc a b)),
      Filter.Tendsto (fun n => fseq n x) Filter.atTop (𝓝 (f x)) := by
  first
  | exact _root_.helperForTheorem_3_6_ae_tendsto_on_uIoc
  | solve | apply _root_.helperForTheorem_3_6_ae_tendsto_on_uIoc <;> assumption

#print axioms recovered_1

lemma recovered_2
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable f (μ := MeasureTheory.volume) a b := by
  first
  | exact _root_.helperForTheorem_3_6_intervalIntegrable_limit
  | solve | apply _root_.helperForTheorem_3_6_intervalIntegrable_limit <;> assumption

#print axioms recovered_2

lemma recovered_3
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b))
    (hf_int : IntervalIntegrable f (μ := MeasureTheory.volume) a b) :
    Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
      (𝓝 (∫ x in a..b, f x)) := by
  first
  | exact _root_.helperForTheorem_3_6_tendsto_intervalIntegral
  | solve | apply _root_.helperForTheorem_3_6_tendsto_intervalIntegral <;> assumption

#print axioms recovered_3

theorem recovered_4
    {a b : ℝ} (_hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable f (μ := MeasureTheory.volume) a b ∧
      Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
        (𝓝 (∫ x in a..b, f x)) := by
  first
  | exact _root_.uniformLimit_intervalIntegral
  | solve | apply _root_.uniformLimit_intervalIntegral <;> assumption

#print axioms recovered_4

theorem recovered_5
    {a b : ℝ} (_hab : a ≤ b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable f (μ := MeasureTheory.volume) a b ∧
      Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
        (𝓝 (∫ x in a..b, f x)) := by
  first
  | exact _root_.uniformLimit_intervalIntegral_interchange
  | solve | apply _root_.uniformLimit_intervalIntegral_interchange <;> assumption

#print axioms recovered_5

lemma recovered_6
    {a b : ℝ} {fseq : ℕ → ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b) :
    ∀ n,
      IntervalIntegrable
        (fun x => (Finset.range n).sum (fun i => fseq i x))
        (μ := MeasureTheory.volume) a b := by
  first
  | exact _root_.helperForTheorem_3_8_intervalIntegrable_partialSums
  | solve | apply _root_.helperForTheorem_3_8_intervalIntegrable_partialSums <;> assumption

#print axioms recovered_6

lemma recovered_7
    {a b : ℝ} {fseq : ℕ → ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b) :
    ∀ n,
      (∫ x in a..b, (Finset.range n).sum (fun i => fseq i x)) =
        (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x) := by
  first
  | exact _root_.helperForTheorem_3_8_intervalIntegral_partialSums
  | solve | apply _root_.helperForTheorem_3_8_intervalIntegral_partialSums <;> assumption

#print axioms recovered_7

lemma recovered_8
    {a b : ℝ} {fseq : ℕ → ℝ → ℝ} {s : ℝ → ℝ} {partials : ℕ → ℝ → ℝ}
    (hrewrite :
      ∀ n,
        (∫ x in a..b, partials n x) =
          (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x))
    (htend :
      Filter.Tendsto (fun n => ∫ x in a..b, partials n x) Filter.atTop
        (𝓝 (∫ x in a..b, s x))) :
    Filter.Tendsto
      (fun n => (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x))
      Filter.atTop (𝓝 (∫ x in a..b, s x)) := by
  first
  | exact _root_.helperForTheorem_3_8_tendsto_integral_partials
  | solve | apply _root_.helperForTheorem_3_8_tendsto_integral_partials <;> assumption

#print axioms recovered_8

lemma recovered_9
    {g : ℕ → ℝ} {L : ℝ}
    (h :
      Filter.Tendsto (fun n => (Finset.range n).sum g) Filter.atTop (𝓝 L)) :
    HasSum g L (L := SummationFilter.conditional ℕ) := by
  first
  | exact _root_.helperForTheorem_3_8_hasSumConditional_of_tendsto_range
  | solve | apply _root_.helperForTheorem_3_8_hasSumConditional_of_tendsto_range <;> assumption

#print axioms recovered_9

lemma recovered_10
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {s : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif :
      TendstoUniformlyOn
        (fun n x => (Finset.range n).sum (fun i => fseq i x))
        s Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable s (μ := MeasureTheory.volume) a b ∧
      HasSum (fun n => ∫ x in a..b, fseq n x) (∫ x in a..b, s x)
        (L := SummationFilter.conditional ℕ) := by
  first
  | exact _root_.helperForTheorem_3_8_intervalIntegral_hasSumConditional
  | solve | apply _root_.helperForTheorem_3_8_intervalIntegral_hasSumConditional <;> assumption

#print axioms recovered_10

lemma recovered_11
    {f : ℕ → ℝ} {L : ℝ}
    (h_cond : HasSum f L (L := SummationFilter.conditional ℕ))
    (h_summable : Summable f) :
    HasSum f L := by
  first
  | exact _root_.helperForTheorem_3_8_hasSum_of_summable_unconditional
  | solve | apply _root_.helperForTheorem_3_8_hasSum_of_summable_unconditional <;> assumption

#print axioms recovered_11

theorem recovered_12
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {s : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif :
      TendstoUniformlyOn
        (fun n x => (Finset.range n).sum (fun i => fseq i x))
        s Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable s (μ := MeasureTheory.volume) a b ∧
      HasSum (fun n => ∫ x in a..b, fseq n x) (∫ x in a..b, s x)
        (L := SummationFilter.conditional ℕ) := by
  first
  | exact _root_.uniformSeries_intervalIntegral
  | solve | apply _root_.uniformSeries_intervalIntegral <;> assumption

#print axioms recovered_12

lemma recovered_13
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ n / n) (-Real.log (1 - r)) := by
  first
  | exact _root_.helperForExample_3_6_3_hasSum_power_div
  | solve | apply _root_.helperForExample_3_6_3_hasSum_power_div <;> assumption

#print axioms recovered_13

lemma recovered_14
    {r : ℝ} (h : Summable (fun n : ℕ ↦ r ^ n / n)) :
    (∑' n : ℕ, r ^ (n + 1) / (n + 1)) = ∑' n : ℕ, r ^ n / n := by
  first
  | exact _root_.helperForExample_3_6_3_tsum_shift_pow_div
  | solve | apply _root_.helperForExample_3_6_3_tsum_shift_pow_div <;> assumption

#print axioms recovered_14

theorem recovered_15
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    -Real.log (1 - r) = ∑' n : ℕ, r ^ (n + 1) / (n + 1) := by
  first
  | exact _root_.log_one_sub_eq_tsum_power_div
  | solve | apply _root_.log_one_sub_eq_tsum_power_div <;> assumption

#print axioms recovered_15
end Section06
end Chap03



end Recovery_F_2f45253df3bef1ea5762c9f0
