module

public import Mathlib.Analysis.Normed.Lp.PiLp

namespace WithLp

/-- For a finite family `x : Fin n → ℝ` of real numbers and `p : ℝ` with `1 ≤ p`, the `l_p`
norm of the `PiLp (ENNReal.ofReal p)` copy of `x` is the coordinate power mean
`(∑ i, |x i| ^ p) ^ (1 / p)`. -/
public theorem norm_toLp_eq_sum_abs_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x : Fin n → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  simpa [PiLp.toLp_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
    (PiLp.norm_eq_sum (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0)
      (WithLp.toLp (ENNReal.ofReal p) x))

/-- For a finite family `u : Fin m → E i` of vectors in normed spaces and `p : ℝ` with `1 ≤ p`,
the `l_p` norm of the `PiLp (ENNReal.ofReal p)` copy of `u` is the coordinate power mean
`(∑ i, ‖u i‖ ^ p) ^ (1 / p)`. -/
public theorem norm_toLp_eq_sum_component_norm_rpow {m : ℕ} {p : ℝ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] (hp : 1 ≤ p) (u : ∀ i : Fin m, E i) :
    ‖WithLp.toLp (ENNReal.ofReal p) u‖ = (∑ i, ‖u i‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  simpa [PiLp.toLp_apply, ENNReal.toReal_ofReal hp0.le] using
    (PiLp.norm_eq_sum
      (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0)
      (WithLp.toLp (ENNReal.ofReal p) u))

end WithLp
