module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/- Lemma 12.0.1: for every real `x > 0`, one has `Real.log (1 + x) < x`.
The checked theorem applies at `y = 1 + x`: positivity of `x` gives `0 < y` and
`y ≠ 1`, and its conclusion simplifies using `y - 1 = x`. -/
#check (Real.log_lt_sub_one_of_pos : ∀ {y : ℝ}, 0 < y → y ≠ 1 → Real.log y < y - 1)
