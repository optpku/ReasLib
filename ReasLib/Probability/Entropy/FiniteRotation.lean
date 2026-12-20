/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Entropy.Dynamical
public import ReasLib.Probability.UniformOn
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Data.ZMod.Basic

/-!
# Entropy of finite cyclic rotations

Right translation on `ZMod n` by a natural-number residue has `n`-fold
iterate equal to the identity. When `n` is nonzero, the translation has zero
Kolmogorov–Sinai entropy for the uniform probability measure, by the
vanishing result for finite measurable spaces.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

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
