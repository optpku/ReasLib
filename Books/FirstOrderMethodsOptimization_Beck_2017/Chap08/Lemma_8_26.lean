module

public import ReasLib.Analysis.SumIntegralComparisons

open scoped Interval

/- Lemma 8.26: The sum of integer samples of a continuous nonincreasing real function on
`[a - 1, b + 1]` lies between its integrals over `[a, b + 1]` and `[a - 1, b]`. -/
#check (_root_.sum_integer_samples_bounds_intervalIntegrals_of_antitoneOn :
    ∀ (f : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (h_cont : ContinuousOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ))))
    (h_anti : AntitoneOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ)))),
    ((∫ t in (a : ℝ)..(((b + 1 : ℤ) : ℝ)), f t) ≤
      Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ))) ∧
      (Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ)) ≤
        ∫ t in (((a - 1 : ℤ) : ℝ))..(b : ℝ), f t))
