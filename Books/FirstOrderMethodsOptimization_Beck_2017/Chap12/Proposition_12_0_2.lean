module

public import ReasLib.Analysis.Series.PSeries

/- Proposition 12.0.2: the series of reciprocal squares starting at one converges. -/
#check (one_div_nat_sq_summable_from_one :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)))
