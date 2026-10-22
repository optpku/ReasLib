module

public import ReasLib.Analysis.InfiniteProduct

open Filter
open scoped Topology

#check (prod_one_sub_le_exp_neg_sum_range :
  ∀ {b : ℕ → ℝ}, (∀ n, b n < 1) → ∀ m : ℕ,
    ∏ n ∈ Finset.range m, (1 - b n) ≤ Real.exp (-∑ n ∈ Finset.range m, b n))

#check (tprod_one_sub_ne_zero_of_summable :
  ∀ {b : ℕ → ℝ}, (∀ n, 0 ≤ b n) → (∀ n, b n < 1) → Summable b →
    ∏' n, (1 - b n) ≠ 0)

#check (summable_prod_one_sub_not_tendsto_zero_range :
  ∀ {b : ℕ → ℝ}, (∀ n, 0 ≤ b n) → (∀ n, b n < 1) → Summable b →
    ¬ Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0))

#check (prod_one_sub_tendsto_zero_iff_not_summable_range :
  ∀ {b : ℕ → ℝ}, (∀ n, 0 ≤ b n) → (∀ n, b n < 1) →
    (Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) ↔
      ¬ Summable b))

section
variable {b : ℕ → ℝ}

#check (Filter.tendsto_add_atTop_iff_nat
  (f := fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) (l := 𝓝 0) 1 :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range (m + 1), (1 - b n)) atTop (𝓝 0) ↔
      Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0))

end

/- Lemma 13.16: for a real sequence with `0 ≤ b n < 1` for every `n`, the partial
products `∏_{n=0}^m (1 - b n)` tend to zero exactly when the series `∑ b n` diverges. -/
#check (prod_one_sub_tendsto_zero_iff_not_summable :
  ∀ {b : ℕ → ℝ}, (∀ n, 0 ≤ b n) → (∀ n, b n < 1) →
    (Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range (m + 1), (1 - b n)) atTop (𝓝 0) ↔
      ¬ Summable b))
