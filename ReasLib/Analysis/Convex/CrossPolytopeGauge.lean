/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Convex.Gauge
public import ReasLib.Analysis.Convex.CrossPolytope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Gauges of cross-polytopes

The gauge of the unit cross-polytope is the sum of the absolute coordinates.
Translating the half-centered cross-polytope to the origin gives a gauge
equal to `2 / p` times that sum in dimension `p`. The formula covers the
zero-dimensional case, where the gauge vanishes.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 6.5.
-/

public section

open scoped BigOperators Pointwise

namespace CrossPolytope

variable {p : ℕ}

/-- The gauge of the unit octahedron at `r` is the sum of the absolute coordinates of `r`. -/
lemma gauge_octahedron_eq_sum_abs
    (r : Fin p → ℝ) :
    gauge (octahedron p) r = ∑ i : Fin p, |r i| := by
  let s : ℝ := ∑ i : Fin p, |r i|
  have hs_nonneg : 0 ≤ s := by
    -- The `ℓ¹` norm is a sum of nonnegative terms.
    dsimp [s]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (r i)
  rw [gauge_def']
  have hset :
      {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ t⁻¹ • r ∈ octahedron p} =
        {t : ℝ | 0 < t ∧ s ≤ t} := by
    ext t
    constructor
    · intro ht
      rcases ht with ⟨ht_pos, ht_mem⟩
      have hr_mem : r ∈ t • octahedron p := by
        exact (Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne' (octahedron p) r).2 ht_mem
      -- Membership in a positive dilate is exactly the upper-ray condition `s ≤ t`.
      exact ⟨ht_pos,
        (mem_smul_octahedron_iff_sum_abs_le (p := p) (a := t) ht_pos.le r).1 hr_mem⟩
    · intro ht
      rcases ht with ⟨ht_pos, hs_le_t⟩
      have hr_mem : r ∈ t • octahedron p := by
        exact (mem_smul_octahedron_iff_sum_abs_le (p := p) (a := t) ht_pos.le r).2 hs_le_t
      exact ⟨ht_pos,
        (Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne' (octahedron p) r).1 hr_mem⟩
  rw [hset]
  by_cases hs_zero : s = 0
  · have hupper_ray : {t : ℝ | 0 < t ∧ s ≤ t} = Set.Ioi 0 := by
      -- When the `ℓ¹` norm is zero, the only remaining condition is positivity.
      ext t
      constructor
      · intro ht
        exact ht.1
      · intro ht
        have hle : s ≤ t := by
          simpa [hs_zero] using ht.le
        exact ⟨ht, hle⟩
    rw [hupper_ray, csInf_Ioi]
    exact hs_zero.symm
  · have hs_ne_zero : 0 ≠ s := by
      exact fun hzero => hs_zero hzero.symm
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg hs_ne_zero
    have hupper_ray : {t : ℝ | 0 < t ∧ s ≤ t} = Set.Ici s := by
      -- For a positive `ℓ¹` norm, the upper ray starts at `s`.
      ext t
      constructor
      · intro ht
        exact ht.2
      · intro ht
        exact ⟨hs_pos.trans_le ht, ht⟩
    rw [hupper_ray, csInf_Ici]

/-- The gauge of the translated half-centered octahedron at `r` is `2 / p` times the sum
of the absolute coordinates of `r`. Both sides are zero in dimension zero. -/
theorem gauge_translate_halfCenteredOctahedron_eq_sum_abs
    (r : Fin p → ℝ) :
    gauge {rho : Fin p → ℝ | halfCenter p + rho ∈ halfCenteredOctahedron p} r =
      (2 / (p : ℝ)) * ∑ i : Fin p, |r i| := by
  have hhalf_nonneg : 0 ≤ ((p : ℝ) / 2) := by
    positivity
  -- Rewrite the translated set as a scaled canonical octahedron.
  rw [halfCenteredOctahedron_translate_eq_smul]
  have hscale :
      gauge (((p : ℝ) / 2) • octahedron p) r =
        (((p : ℝ) / 2 : ℝ)⁻¹) * gauge (octahedron p) r := by
    -- Gauge rescales contravariantly under dilation of the underlying set.
    simpa [Pi.smul_apply] using
      congrArg (fun g : (Fin p → ℝ) → ℝ => g r)
        (gauge_smul_left_of_nonneg (s := octahedron p) (a := (p : ℝ) / 2) hhalf_nonneg)
  rw [hscale, gauge_octahedron_eq_sum_abs]
  by_cases hp_zero : p = 0
  · -- In the degenerate zero-dimensional case, both coefficients vanish.
    subst hp_zero
    simp
  · have hp_pos_nat : 0 < p := Nat.pos_of_ne_zero hp_zero
    have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp_pos_nat
    have hcoeff : (((p : ℝ) / 2 : ℝ)⁻¹) = 2 / (p : ℝ) := by
      -- Simplify the inverse of the scaling factor to the textbook coefficient.
      field_simp [div_eq_mul_inv, hp_pos.ne']
    rw [hcoeff]

end CrossPolytope
