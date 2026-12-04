/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseOrbit/AngularGap/PositiveGap.lean
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic bounds for a corrected gap

At a scale `e ≤ η`, a cubic error bound `K * e ^ 3` implies a quadratic
error bound `ρ * e ^ 2` when `K ≥ 0` and `K * η ≤ ρ`. If a signed
quadratic approximation and its correction each have error at most
`ρ * e ^ 2`, their errors add to give two-sided bounds with modulus `2 * ρ`.

At positive scale, those bounds give a positive corrected gap for leading
coefficient `2` with `ρ < 1`, or leading coefficient `1` with `ρ < 1 / 2`.
The module also bounds `a ^ 2 + b ^ 2 - a * b` below by `3 * a ^ 2 / 4`
by completing the square in `b`.
-/

public section

namespace Real

/-- A cubic bound on the magnitude of a correction implies a quadratic bound when the
scale `e` is at most `η` and the nonnegative cubic coefficient `K` satisfies `K * η ≤ ρ`. -/
theorem abs_le_quadratic_of_cubic
    (e η ρ K c : ℝ)
    (hη : e ≤ η) (hK : 0 ≤ K)
    (hKη : K * η ≤ ρ)
    (hc : |c| ≤ K * e ^ 3) :
    |c| ≤ ρ * e ^ 2 := by
  have hKe : K * e ≤ K * η :=
    mul_le_mul_of_nonneg_left hη hK
  have he2 : 0 ≤ e ^ 2 := sq_nonneg e
  calc
    |c| ≤ K * e ^ 3 := hc
    _ = (K * e) * e ^ 2 := by ring
    _ ≤ (K * η) * e ^ 2 :=
      mul_le_mul_of_nonneg_right hKe he2
    _ ≤ ρ * e ^ 2 :=
      mul_le_mul_of_nonneg_right hKη he2

/-- A quadratic remainder around the signed leading term and a quadratic correction, both
with modulus `ρ`, bound the corrected gap `-a + c` on both sides with modulus `2 * ρ`. -/
theorem quadratic_gap_bounds
    (lead e ρ a c : ℝ)
    (hrem : |a + lead * e ^ 2| ≤ ρ * e ^ 2)
    (hc : |c| ≤ ρ * e ^ 2) :
    (lead - 2 * ρ) * e ^ 2 ≤ -a + c ∧
      -a + c ≤ (lead + 2 * ρ) * e ^ 2 := by
  have hrem' := abs_le.mp hrem
  have hc' := abs_le.mp hc
  constructor
  · nlinarith [hrem'.2, hc'.1]
  · nlinarith [hrem'.1, hc'.2]

/-- A quadratic remainder and a cubic correction at a scale bounded by `η` give
a two-sided bound for `-a + c` with modulus `2 * ρ` when `0 ≤ K` and `K * η ≤ ρ`. -/
theorem quadratic_gap_bounds_of_cubic
    (lead e η ρ K a c : ℝ)
    (hη : e ≤ η) (hK : 0 ≤ K)
    (hKη : K * η ≤ ρ)
    (hrem : |a + lead * e ^ 2| ≤ ρ * e ^ 2)
    (hc : |c| ≤ K * e ^ 3) :
    (lead - 2 * ρ) * e ^ 2 ≤ -a + c ∧
      -a + c ≤ (lead + 2 * ρ) * e ^ 2 := by
  have hcQuadratic := abs_le_quadratic_of_cubic e η ρ K c hη hK hKη hc
  exact quadratic_gap_bounds lead e ρ a c hrem hcQuadratic

/-- At a positive scale, a quadratic remainder with leading coefficient two and a cubic
correction bounded by the common quadratic modulus `ρ < 1` give the lower bound
`(2 - 2 * ρ) * e ^ 2` and strict positivity of the corrected gap. -/
theorem quadratic_gap_bounds_and_pos_of_lead_two
    (e η ρ K a c : ℝ)
    (he : 0 < e) (hη : e ≤ η) (hK : 0 ≤ K)
    (hKη : K * η ≤ ρ) (hρ : ρ < 1)
    (hrem : |a + 2 * e ^ 2| ≤ ρ * e ^ 2)
    (hc : |c| ≤ K * e ^ 3) :
    (2 - 2 * ρ) * e ^ 2 ≤ -a + c ∧ 0 < -a + c := by
  have hbounds := quadratic_gap_bounds_of_cubic 2 e η ρ K a c
    hη hK hKη hrem hc
  have hcoef : 0 < 2 - 2 * ρ := by
    linarith
  have hpositive : 0 < (2 - 2 * ρ) * e ^ 2 :=
    mul_pos hcoef (sq_pos_of_pos he)
  exact ⟨hbounds.1, hpositive.trans_le hbounds.1⟩

/-- At a positive scale, a quadratic remainder with leading coefficient one and a cubic
correction bounded by the common quadratic modulus `ρ < 1 / 2` give the lower bound
`(1 - 2 * ρ) * e ^ 2` and strict positivity of the corrected gap. -/
theorem quadratic_gap_bounds_and_pos_of_lead_one
    (e η ρ K a c : ℝ)
    (he : 0 < e) (hη : e ≤ η) (hK : 0 ≤ K)
    (hKη : K * η ≤ ρ) (hρ : ρ < 1 / 2)
    (hrem : |a + e ^ 2| ≤ ρ * e ^ 2)
    (hc : |c| ≤ K * e ^ 3) :
    (1 - 2 * ρ) * e ^ 2 ≤ -a + c ∧ 0 < -a + c := by
  have hrem' : |a + 1 * e ^ 2| ≤ ρ * e ^ 2 := by
    simpa only [one_mul] using hrem
  have hbounds := quadratic_gap_bounds_of_cubic 1 e η ρ K a c
    hη hK hKη hrem' hc
  have hcoef : 0 < 1 - 2 * ρ := by
    linarith
  have hpositive : 0 < (1 - 2 * ρ) * e ^ 2 :=
    mul_pos hcoef (sq_pos_of_pos he)
  exact ⟨hbounds.1, hpositive.trans_le hbounds.1⟩

end Real

/-- The mixed quadratic expression `a² + b² - a * b` is bounded below by `3a² / 4`,
with equality at `b = a / 2`. -/
lemma mixed_quadratic_lower_bound_three_quarters (a b : ℝ) :
    (3 / 4 : ℝ) * a ^ (2 : ℕ) ≤ a ^ (2 : ℕ) + b ^ (2 : ℕ) - a * b := by
  nlinarith [sq_nonneg (a / 2 - b)]

end
