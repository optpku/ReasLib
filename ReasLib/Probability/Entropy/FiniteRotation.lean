module

public import ReasLib.Probability.Entropy.Dynamical
public import ReasLib.Probability.UniformOn
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Data.ZMod.Basic

public section

open Function ProbabilityTheory
open scoped ProbabilityTheory

namespace ZMod

/-- The `n`-fold iterate of right translation by the natural cast of `r` on `ZMod n`
is the identity. -/
theorem add_right_iterate_eq_id (n r : ℕ) :
    (((· + (r : ZMod n)) : ZMod n → ZMod n)^[n]) = id := by
  rw [_root_.add_right_iterate, nsmul_eq_mul, ZMod.natCast_self]
  funext x
  simp

/-- For nonzero `n`, right translation by the natural cast of `r` on `ZMod n` has zero
Kolmogorov–Sinai entropy for the uniform probability measure. -/
theorem kolmogorovSinaiEntropy_add_right_eq_zero (n r : ℕ) [NeZero n] :
    h(uniformOn (Set.univ : Set (ZMod n)), ((· + (r : ZMod n)) : ZMod n → ZMod n),
      (measurePreserving_add_right_uniformOn_univ (r : ZMod n)).measurable) = 0 :=
  kolmogorovSinaiEntropy_eq_zero_of_finite _ _ _

end ZMod
