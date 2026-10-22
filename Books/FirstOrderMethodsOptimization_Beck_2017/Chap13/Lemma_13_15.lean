module

public import ReasLib.Analysis.Series.SquareTail

@[expose] public section

/- Lemma 13.15: eventually_tail_sq_lt_of_not_infinite. -/
#check (_root_.eventually_tail_sq_lt_of_not_infinite :
    ∀ {a : ℕ → ℝ} {ε : ℝ}
    (hfinite :
      ¬ Set.Infinite
        {k : ℕ |
          0 < k ∧
            ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
              ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)}),
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K,
      ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
        ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))))

section

variable (a : ℕ → ℝ) (k n : ℕ)

/- Lemma 13.15: shifted_sq_nonneg, the nonnegativity of each shifted square. -/
#check (sq_nonneg (a (n + k)) : 0 ≤ (a (n + k)) ^ 2)

end

/- Lemma 13.15: real_tail_sq_lt_of_ennreal_tail_sq_lt. -/
#check (_root_.real_tail_sq_lt_of_ennreal_tail_sq_lt :
    ∀ {a : ℕ → ℝ} {k : ℕ} {r : ℝ}
    (_hr : 0 ≤ r)
    (htail : ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) < ENNReal.ofReal r),
    ∑' n : ℕ, (a (n + k)) ^ 2 < r)

/- Lemma 13.15: summable_shifted_sq_of_ennreal_tail_lt. -/
#check (_root_.summable_shifted_sq_of_ennreal_tail_lt :
    ∀ {a : ℕ → ℝ} {k : ℕ} {r : ℝ}
    (htail : ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) < ENNReal.ofReal r),
    Summable (fun n ↦ (a (n + k)) ^ 2))

/- Lemma 13.15: rpow_sum_Ico_lower_bound. -/
#check (_root_.rpow_sum_Ico_lower_bound :
    ∀ {δ : ℝ} (hδ : 0 < δ) {K n : ℕ} (hKn : K ≤ n),
    (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) ≤
      Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ))

/- Lemma 13.15: weighted_square_interval_lower_bound. -/
#check (_root_.weighted_square_interval_lower_bound :
    ∀ {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K m : ℕ} (_hm : K ≤ m),
    Finset.sum (Finset.Ico K (m + 1))
      (fun n ↦
        ((((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) * (a n) ^ 2)) ≤
      Finset.sum (Finset.Ico K (m + 1))
        (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ)))

/- Lemma 13.15: weighted_square_partial_sum_le_double_sum_add_correction. -/
#check (_root_.weighted_square_partial_sum_le_double_sum_add_correction :
    ∀ {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K m : ℕ} (hm : K ≤ m),
    Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) ≤
      (1 + δ) *
          (Finset.sum (Finset.Ico K (m + 1))
            (fun n ↦ (a n) ^ 2 * Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ))) +
        (K : ℝ) ^ (1 + δ) *
          Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2))

/- Lemma 13.15: double_sum_upper_bound_of_ennreal_tail_decay. -/
#check (_root_.double_sum_upper_bound_of_ennreal_tail_decay :
    ∀ {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))),
    ∀ m ≥ K,
      Finset.sum (Finset.Ico K (m + 1))
        (fun k ↦ (k : ℝ) ^ δ * Finset.sum (Finset.Ico k (m + 1)) (fun n ↦ (a n) ^ 2)) ≤
        Finset.sum (Finset.Ico K (m + 1)) (fun k ↦ (k : ℝ) ^ (-(1 + δ))))

/- Lemma 13.15: square_tail_correction_bound_at_K. -/
#check (_root_.square_tail_correction_bound_at_K :
    ∀ {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))),
    ∀ m ≥ K,
      (K : ℝ) ^ (1 + δ) * Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (a n) ^ 2) ≤
        (K : ℝ) ^ (-δ))

/- Lemma 13.15: weighted_square_partial_sums_bounded_of_ennreal_tail_decay. -/
#check (_root_.weighted_square_partial_sums_bounded_of_ennreal_tail_decay :
    ∀ {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))),
    ∃ C : ℝ, ∀ m ≥ K,
      Finset.sum (Finset.Ico K (m + 1)) (fun n ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2) ≤ C)

/- Lemma 13.15: shifted_finite_cauchy_schwarz_abs_bound. -/
#check (_root_.shifted_finite_cauchy_schwarz_abs_bound :
    ∀ {a : ℕ → ℝ} {δ : ℝ} (m : ℕ),
    Finset.sum (Finset.range m) (fun i ↦ |a (i + 1)|) ≤
      Real.sqrt
          (Finset.sum (Finset.range m)
            (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (1 + δ)) * (a (i + 1)) ^ 2)) *
        Real.sqrt
          (Finset.sum (Finset.range m)
            (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (-(1 + δ))))))

/- Lemma 13.15: summable_abs_of_summable_weighted_sq. -/
#check (_root_.summable_abs_of_summable_weighted_sq :
    ∀ {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hWeighted : Summable (fun n : ℕ ↦ (n : ℝ) ^ (1 + δ) * (a n) ^ 2)),
    Summable (fun n ↦ |a n|))

/- Lemma 13.15: summable_abs_of_eventually_sq_tail_decay. -/
#check (_root_.summable_abs_of_eventually_sq_tail_decay :
    ∀ {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 1 ≤ K)
    (hTail :
      ∀ k ≥ K,
        ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) <
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + 2 * δ)))),
    Summable (fun n ↦ |a n|))

/- Lemma 13.15: tail_sq_ge_rpow_neg_infinitely_often_of_not_summable_abs. -/
#check (_root_.tail_sq_ge_rpow_neg_infinitely_often_of_not_summable_abs :
    ∀ {a : ℕ → ℝ} (ha : ¬ Summable (fun n ↦ |a n|)) {ε : ℝ} (hε : 0 < ε),
    Set.Infinite
      {k : ℕ |
        0 < k ∧
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
            ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)})

/- Lemma 13.15: tail_sq_ge_rpow_neg_frequently_atTop_of_not_summable_abs. -/
#check (_root_.tail_sq_ge_rpow_neg_frequently_atTop_of_not_summable_abs :
    ∀ {a : ℕ → ℝ} (ha : ¬ Summable (fun n ↦ |a n|)) {ε : ℝ} (hε : 0 < ε),
    ∃ᶠ k : ℕ in Filter.atTop,
      0 < k ∧
        ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε))) ≤
          ∑' n : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2))
