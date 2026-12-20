/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Gauge
public import ReasLib.Analysis.Convex.Sublinear

/-!
# Gauges of unit sublevel sets

At any point where a real-valued positively homogeneous function has
nonnegative value, the gauge of its unit sublevel equals that value.
The admissible positive dilation factors are exactly those at least as
large as the function value. In particular, the gauge recovers a
nonnegative sublinear function on a finite real coordinate space.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open Set

namespace Function.PositivelyHomogeneous

/-- At a point where a positively homogeneous real-valued function on a real module is
nonnegative, the gauge of its unit sublevel set equals the function's value. -/
theorem gauge_unit_sublevel_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {g : E → ℝ}
    (hg : g.PositivelyHomogeneous) (r : E) (hnonneg : 0 ≤ g r) :
    gauge {x | g x ≤ 1} r = g r := by
  rw [gauge_def']
  have hscalars : {t ∈ Ioi (0 : ℝ) | t⁻¹ • r ∈ {x | g x ≤ 1}} =
      {t : ℝ | 0 < t ∧ g r ≤ t} := by
    ext t
    change (0 < t ∧ g (t⁻¹ • r) ≤ 1) ↔ (0 < t ∧ g r ≤ t)
    refine and_congr_right fun ht ↦ ?_
    rw [hg r t⁻¹ (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one]
  rw [hscalars]
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · rw [← hzero]
    have hinterval : {t : ℝ | 0 < t ∧ 0 ≤ t} = Ioi 0 := by
      ext t
      change (0 < t ∧ 0 ≤ t) ↔ 0 < t
      exact ⟨And.left, fun ht ↦ ⟨ht, ht.le⟩⟩
    rw [hinterval, csInf_Ioi]
  · have hinterval : {t : ℝ | 0 < t ∧ g r ≤ t} = Ici (g r) := by
      ext t
      change (0 < t ∧ g r ≤ t) ↔ g r ≤ t
      exact ⟨And.right, fun ht ↦ ⟨hpos.trans_le ht, ht⟩⟩
    rw [hinterval, csInf_Ici]

end Function.PositivelyHomogeneous

variable {n : ℕ} {g : (Fin n → ℝ) → ℝ}

/-- The gauge of the unit sublevel set of a nonnegative sublinear function on `ℝ^n`
equals the function at every point. -/
theorem gauge_sublinear_unit_sublevel_set_eq
    (hg_sublinear : g.Sublinear)
    (hg_nonneg : ∀ r : Fin n → ℝ, 0 ≤ g r)
    (r : Fin n → ℝ) :
    gauge (sublinear_unit_sublevel_set g) r = g r :=
  Function.PositivelyHomogeneous.gauge_unit_sublevel_eq
    hg_sublinear.positivelyHomogeneous r (hg_nonneg r)
