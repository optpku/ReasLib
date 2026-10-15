module
public import Mathlib.Analysis.Normed.Lp.PiLp


public import ReasLib.Analysis.Normed.Lp.PiLp

@[expose] public section

/- Definition 1.19: the canonical `PiLp` norm on `Fin n → ℝ` is the textbook `l_p` coordinate
formula. -/
#check (WithLp.norm_toLp_eq_sum_abs_rpow :
  ∀ {n : ℕ} {p : ℝ}, 1 ≤ p → ∀ x : Fin n → ℝ,
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ i : Fin n, |x i| ^ p) ^ (1 / p))
