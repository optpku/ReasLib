/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fenchel conjugates of absolute powers

For Hölder-conjugate exponents `p` and `q`, the scalar Fenchel conjugate of
`x ↦ |x| ^ p / p` is `y ↦ |y| ^ q / q`. Young's inequality gives the upper
bound, and `sign y * |y| ^ (q - 1)` attains it.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
-/

@[expose] public section

noncomputable section

/-- For Hölder-conjugate real exponents `p` and `q`, the scalar Fenchel objective
`x * y - |x| ^ p / p` is bounded above by `|y| ^ q / q`. -/
lemma powerAbsoluteObjective_le_conjugateValue {p q x y : ℝ} (hpq : p.HolderConjugate q) :
    x * y - (|x| ^ p) / p ≤ (|y| ^ q) / q := by
  have hYoung := Real.young_inequality x y hpq
  linarith

/-- For Hölder-conjugate real exponents `p` and `q`, the signed-power extremizer
`Real.sign y * |y| ^ (q - 1)` has absolute value `|y| ^ (q - 1)`, including at `y = 0`. -/
lemma powerAbsoluteSignExtremizerAbs {p q y : ℝ} (hpq : p.HolderConjugate q) :
    |Real.sign y * |y| ^ (q - 1)| = |y| ^ (q - 1) := by
  -- The sign contributes only an absolute value of `1`, with a separate zero case.
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  by_cases hy : y = 0
  · simp [hy, hpq.symm.sub_one_ne_zero]
  · rcases Real.sign_apply_eq_of_ne_zero y hy with hsign | hsign <;> simp [hsign]

/-- For Hölder-conjugate real exponents `p` and `q`, the scalar Fenchel objective
`x * y - |x| ^ p / p` equals `|y| ^ q / q` at `x = Real.sign y * |y| ^ (q - 1)`. -/
lemma powerAbsoluteObjective_eq_conjugateValue_atSignExtremizer {p q y : ℝ}
    (hpq : p.HolderConjugate q) :
    Real.sign y * |y| ^ (q - 1) * y - (|Real.sign y * |y| ^ (q - 1)| ^ p) / p =
      (|y| ^ q) / q := by
  -- Evaluate the explicit signed-power extremizer directly.
  have hpow : (|y| ^ (q - 1)) ^ p = |y| ^ q := by
    rw [← Real.rpow_mul (abs_nonneg y)]
    simp [hpq.symm.sub_one_mul_conj]
  have hsign : Real.sign y * y = |y| := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy, abs_of_neg hy]
      ring
    · simp
    · rw [Real.sign_of_pos hy, abs_of_nonneg hy.le]
      ring
  have hmul : Real.sign y * |y| ^ (q - 1) * y = |y| ^ q := by
    calc
      Real.sign y * |y| ^ (q - 1) * y = |y| ^ (q - 1) * (Real.sign y * y) := by ring
      _ = |y| ^ (q - 1) * |y| := by rw [hsign]
      _ = |y| ^ ((q - 1) + 1) := by
        symm
        have hAdd : |y| ^ ((q - 1) + 1) = |y| ^ (q - 1) * |y| ^ (1 : ℝ) :=
          Real.rpow_add_of_nonneg (x := |y|) (y := q - 1) (z := 1)
            (abs_nonneg y) hpq.symm.sub_one_pos.le zero_le_one
        simpa [Real.rpow_one] using hAdd
      _ = |y| ^ q := by ring_nf
  have habs : |Real.sign y * |y| ^ (q - 1)| ^ p = |y| ^ q := by
    rw [powerAbsoluteSignExtremizerAbs hpq, hpow]
  have hcoeff : (1 - 1 / p) * |y| ^ q = (1 / q) * |y| ^ q := by
    have hInv := congrArg (fun t : ℝ ↦ t * |y| ^ q) hpq.one_sub_inv
    simpa [one_div] using hInv
  calc
    Real.sign y * |y| ^ (q - 1) * y - (|Real.sign y * |y| ^ (q - 1)| ^ p) / p
        = |y| ^ q - (|y| ^ q) / p := by rw [hmul, habs]
    _ = (1 - 1 / p) * |y| ^ q := by ring
    _ = (1 / q) * |y| ^ q := hcoeff
    _ = (|y| ^ q) / q := by ring

/-- For Hölder-conjugate real exponents `p` and `q`, the `EReal` lift of
`x * y - |x| ^ p / p` has greatest value equal to the lift of `|y| ^ q / q`. -/
lemma powerAbsoluteObjectiveEReal_isGreatest {p q y : ℝ} (hpq : p.HolderConjugate q) :
    IsGreatest (Set.range (fun x : ℝ ↦ ((x * y - (|x| ^ p) / p : ℝ) : EReal)))
      (((|y| ^ q) / q : ℝ) : EReal) := by
  refine ⟨?_, ?_⟩
  · -- The same sign extremizer witnesses attainment after coercing to `EReal`.
    refine ⟨Real.sign y * |y| ^ (q - 1), ?_⟩
    exact congrArg (fun t : ℝ ↦ (t : EReal)) <| by
      exact powerAbsoluteObjective_eq_conjugateValue_atSignExtremizer (hpq := hpq) (y := y)
  · -- Order preservation under coercion transfers the real upper bound to the `EReal` range.
    intro z hz
    rcases hz with ⟨x, rfl⟩
    change (((x * y - (|x| ^ p) / p : ℝ) : EReal) ≤ (((|y| ^ q) / q : ℝ) : EReal))
    have hbound := powerAbsoluteObjective_le_conjugateValue (hpq := hpq) (x := x) (y := y)
    exact_mod_cast hbound

/-- For Hölder-conjugate real exponents `p` and `q`, the scalar Fenchel objective
`x ↦ x * y - |x| ^ p / p` attains its maximum `|y| ^ q / q`. -/
theorem power_absolute_function_conjugate_isGreatest {p q : ℝ} (hpq : p.HolderConjugate q)
    (y : ℝ) :
    IsGreatest (Set.range fun x : ℝ ↦ x * y - (|x| ^ p) / p) ((|y| ^ q) / q) := by
  refine ⟨?_, ?_⟩
  · -- The sign extremizer realizes the equality case of Young's inequality.
    refine ⟨Real.sign y * |y| ^ (q - 1), ?_⟩
    exact powerAbsoluteObjective_eq_conjugateValue_atSignExtremizer (hpq := hpq) (y := y)
  · -- Every other value is bounded above by the same Young-inequality estimate.
    intro z hz
    rcases hz with ⟨x, rfl⟩
    exact powerAbsoluteObjective_le_conjugateValue (hpq := hpq) (x := x) (y := y)

-- Rewrite the primal conjugate through
-- `conjugate_function_primal_apply`, then identify the resulting defining `sSup` with the
-- greatest value from `power_absolute_function_conjugate_isGreatest`.
/-- For Hölder-conjugate real exponents `p` and `q`, the primal Fenchel conjugate
of the `EReal` lift of `x ↦ |x| ^ p / p` at `y` is the lift of `|y| ^ q / q`. -/
theorem power_absolute_function_conjugate_eq {p q : ℝ} (hpq : p.HolderConjugate q) (y : ℝ) :
    conjugate_function_primal (fun x : ℝ ↦ (((|x| ^ p) / p : ℝ) : EReal)) y =
      (((|y| ^ q) / q : ℝ) : EReal) := by
  -- Rewrite the primal conjugate into the EReal supremum of the scalar Fenchel objective.
  rw [conjugate_function_primal_apply, conjugate_function_apply]
  have hinner : ∀ x : ℝ, inner ℝ x y = x * y := fun x ↦ by
    simpa using (RCLike.inner_apply' x y : inner ℝ x y = x * y)
  have hobj :
      (fun x : ℝ ↦ ((((InnerProductSpace.toDualMap ℝ ℝ) y) x : ℝ) : EReal) -
        ((((|x| ^ p) / p : ℝ) : EReal))) =
        (fun x : ℝ ↦ ((x * y - (|x| ^ p) / p : ℝ) : EReal)) := by
    -- Normalize the dual pairing on `ℝ` to the scalar product `x * y`.
    funext x
    rw [InnerProductSpace.toDualMap_apply_apply, real_inner_comm, hinner, EReal.coe_sub]
  change sSup (Set.range (fun x : ℝ ↦ ((((InnerProductSpace.toDualMap ℝ ℝ) y) x : ℝ) : EReal) -
    ((((|x| ^ p) / p : ℝ) : EReal)))) = (((|y| ^ q) / q : ℝ) : EReal)
  rw [hobj]
  -- The EReal supremum is the greatest element supplied by the real optimization theorem.
  exact (powerAbsoluteObjectiveEReal_isGreatest (hpq := hpq) (y := y)).csSup_eq


end
