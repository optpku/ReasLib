/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Iterated derivatives of scalar formal power series

For a real scalar formal power series with coefficients `c`, evaluating the
degree-`n` coefficient of its `k`th derivative series at unit directions gives
`c (n + k)` times `(n + k)! / n!`. Evaluating the corresponding diagonal term
at `y` contributes the factor `y ^ n`. The first derivative series evaluated
at the unit direction is itself a scalar series with coefficients
`c (n + 1) * (n + 1)`.

## References

* Terence Tao, *Analysis II*, Section 4.2.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 3.
-/

@[expose] public section

/-- For a scalar formal power series, evaluating the next iterated derivative coefficient at ones multiplies the next coefficient by its degree. -/
private lemma FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one_succ
    (c : ℕ → ℝ) (k n : ℕ) :
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries (k + 1)).coeff n)
      (fun _ : Fin (k + 1) => (1 : ℝ))
      =
    (n + 1 : ℝ) *
      (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k).coeff (n + 1))
        (fun _ : Fin k => (1 : ℝ)) := by
  have htail : Fin.tail (fun _ : Fin (k + 1) => (1 : ℝ)) = fun _ : Fin k => (1 : ℝ) := by
    funext i
    simp [Fin.tail]
  rw [show ((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries (k + 1)).coeff n =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ) ℝ).symm
        (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k).derivSeries.coeff n) by
      rfl]
  simp [continuousMultilinearCurryLeftEquiv_symm_apply,
    FormalMultilinearSeries.derivSeries_coeff_one, nsmul_eq_mul, htail]

/-- The coefficient of the `k`th iterated derivative of a scalar formal power series, evaluated at ones, is `c (n + k)` times the factorial ratio `(n + k)! / n!`. -/
lemma FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one
    (c : ℕ → ℝ) (k n : ℕ) :
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k).coeff n)
      (fun _ : Fin k => (1 : ℝ))
      =
    c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) := by
  induction k generalizing n with
  | zero =>
      have hn : (Nat.factorial n : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero n
      calc
        (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries 0).coeff n)
            (fun _ : Fin 0 => (1 : ℝ))
            = c n := by
                change (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries 0) n
                  (fun _ : Fin n => (1 : ℝ))
                  (fun _ : Fin 0 => (1 : ℝ))) = c n
                simp [FormalMultilinearSeries.iteratedFDerivSeries,
                  ContinuousLinearMap.compFormalMultilinearSeries_apply,
                  continuousMultilinearCurryFin0_symm_apply,
                  FormalMultilinearSeries.ofScalars]
        _ = c n * ((Nat.factorial n : ℝ) / (Nat.factorial n : ℝ)) := by
            rw [div_self hn]
            ring
        _ = c (n + 0) * ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) := by
            simp
  | succ k ih =>
      rw [FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one_succ c k n, ih (n + 1)]
      have hn : (Nat.factorial n : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero n
      have hfacn1 : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
        norm_num [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hratio :
          (n + 1 : ℝ) * ((Nat.factorial (n + 1 + k) : ℝ) / (Nat.factorial (n + 1) : ℝ)) =
            ((Nat.factorial (n + 1 + k) : ℝ) / (Nat.factorial n : ℝ)) := by
        rw [hfacn1]
        field_simp [hn]
      calc
        (n + 1 : ℝ) *
            (c (n + 1 + k) * ((Nat.factorial (n + 1 + k) : ℝ) / (Nat.factorial (n + 1) : ℝ)))
            = c (n + 1 + k) *
                ((n + 1 : ℝ) *
                  ((Nat.factorial (n + 1 + k) : ℝ) / (Nat.factorial (n + 1) : ℝ))) := by
                  ring
        _ = c (n + 1 + k) * ((Nat.factorial (n + 1 + k) : ℝ) / (Nat.factorial n : ℝ)) := by
              rw [hratio]
        _ = c (n + (k + 1)) *
              ((Nat.factorial (n + (k + 1)) : ℝ) / (Nat.factorial n : ℝ)) := by
              simp [Nat.add_left_comm, Nat.add_comm]

/-- The diagonal term of the `k`th iterated derivative of a scalar formal power series, evaluated at ones in its derivative arguments, is the factorial-weighted coefficient times `y ^ n`. -/
lemma FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_apply
    (c : ℕ → ℝ) (k n : ℕ) (y : ℝ) :
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k n)
      (fun _ : Fin n => y))
      (fun _ : Fin k => (1 : ℝ))
      = c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * y ^ n := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  calc
    ((p.iteratedFDerivSeries k n) (fun _ : Fin n => y)) (fun _ : Fin k => (1 : ℝ))
        = (((∏ i : Fin n, y) • (p.iteratedFDerivSeries k).coeff n) (fun _ : Fin k => (1 : ℝ))) := by
            simpa [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
    _ = (∏ i : Fin n, y) * (((p.iteratedFDerivSeries k).coeff n) (fun _ : Fin k => (1 : ℝ))) := by
          simp [smul_eq_mul]
    _ = y ^ n * (((p.iteratedFDerivSeries k).coeff n) (fun _ : Fin k => (1 : ℝ))) := by
          simp
    _ = y ^ n * (c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ))) := by
          rw [FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one c k n]
    _ = c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * y ^ n := by
          ring

/-- Differentiating a scalar formal power series shifts the coefficients
and multiplies by the expected linear factor. -/
theorem FormalMultilinearSeries.ofScalars_derivSeries
    (c : ℕ → ℝ) :
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries
        ((FormalMultilinearSeries.ofScalars ℝ c).derivSeries) =
      FormalMultilinearSeries.ofScalars ℝ (fun m : ℕ ↦ c (m + 1) * (m + 1 : ℝ)) := by
  -- Evaluate the derivative-series coefficient at `1`; for scalar series this is exactly
  -- `(m + 1) * c (m + 1)`.
  ext m
  simp [ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.derivSeries_coeff_one,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
