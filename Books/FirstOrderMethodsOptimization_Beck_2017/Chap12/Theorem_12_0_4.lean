module

public import ReasLib.Analysis.PSeries

open scoped BigOperators
open Bornology

/- Theorem 12.0.4: the sequence `s_m = ∑_{n=1}^m 1 / n^2` is bounded. -/
#check (one_div_nat_sq_partialSums_isBounded :
    IsBounded
      (Set.range (fun m : ℕ ↦ ∑ n ∈ Finset.range m, 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))))
