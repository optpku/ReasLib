module
public import Mathlib.Analysis.Normed.Lp.PiLp


public import ReasLib.Analysis.Normed.Lp.PiLp

@[expose] public section

/- Definition 1.36: the composite `l_p` norm on a finite Cartesian product of normed vector
spaces is the canonical `PiLp` construction, i.e. the `L^p` norm on the `WithLp` copy of the
finite product. -/
#check (WithLp.norm_toLp_eq_sum_component_norm_rpow :
  ∀ {m : ℕ} {p : ℝ} {E : Fin m → Type*} [∀ i, NormedAddCommGroup (E i)],
    1 ≤ p → ∀ u : ∀ i : Fin m, E i,
      ‖WithLp.toLp (ENNReal.ofReal p) u‖ = (∑ i : Fin m, ‖u i‖ ^ p) ^ (1 / p))
