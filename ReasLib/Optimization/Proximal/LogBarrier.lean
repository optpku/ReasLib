/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Proximal.Scalar.LogBarrier
public import ReasLib.Optimization.Proximal.Separable

/-!
# Proximal mapping of the logarithmic barrier

For a positive coefficient `lam`, the separable negative-log barrier on the positive
orthant of a finite Euclidean space has a unique proximal point. Its coordinate at
input `x j` is `(x j + Real.sqrt (x j ^ 2 + 4 * lam)) / 2`. The vector formula
follows by applying the scalar barrier formula in each coordinate.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

open WithLp (toLp)
open scoped Pointwise

variable {ι : Type*} [Fintype ι]

/-- For a positive common coefficient `lam`, the proximal set of the separable negative-log
barrier on a finite Euclidean product is a singleton at every input `x`. The singleton point has
coordinate `(x j + Real.sqrt (x j ^ 2 + 4 * lam)) / 2` at index `j`. -/
theorem prox_log_barrier_penalty_eq_singleton {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    prox[PiLp.separableSum (fun _ ↦ (lam : EReal) • negative_log_barrier)] x =
      {toLp 2 (fun j ↦ (x j + Real.sqrt (x j ^ 2 + 4 * lam)) / 2)} := by
  have hlamE : 0 < (lam : EReal) := by
    exact_mod_cast hlam
  have hproper :
      ∀ _ : ι, IsProperExtendedRealFunction ((lam : EReal) • negative_log_barrier) := by
    intro _
    refine ⟨?_, ?_⟩
    · intro t
      by_cases ht : 0 < t
      · simpa [negative_log_barrier, ht, Pi.smul_apply, smul_eq_mul] using
          EReal.coe_ne_bot (lam * (-Real.log t))
      · simp [negative_log_barrier, ht, Pi.smul_apply, smul_eq_mul,
          EReal.mul_top_of_pos hlamE]
    · refine ⟨1, ?_⟩
      rw [mem_effective_domain]
      simp [negative_log_barrier, Pi.smul_apply, smul_eq_mul, ← EReal.coe_mul]
  refine
    (prox_separableSum_eq_singleton_iff_coordinatewise
      (fun _ ↦ (lam : EReal) • negative_log_barrier)
      hproper
      x
      (toLp 2 (fun j ↦ (x j + Real.sqrt (x j ^ 2 + 4 * lam)) / 2))).2 ?_
  intro j
  simpa using prox_scalar_log_barrier_penalty_eq_singleton lam hlam (x j)
