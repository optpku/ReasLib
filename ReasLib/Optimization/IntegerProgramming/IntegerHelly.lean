/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.IntegerProgramming.IntegralPresentation
public import ReasLib.Optimization.IntegerProgramming.IntegerVectorParity
import ReasLib.Optimization.Constraints.InfeasibleRelaxation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The integer Helly bound for rational inequalities

A rational system in dimension `n` with no integer solution and with an integer
solution after deletion of any single row has at most `2 ^ n` rows. The proof
clears denominators and constructs a tight integer witness for each row. Two
witnesses with the same coordinate parities would have an integer midpoint that
satisfies every row of the still-infeasible relaxation. The witnesses therefore
have distinct parity vectors.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

public section

open scoped BigOperators Matrix

namespace IntegerHelly

open IntegerVector (intHalfSum cast_intHalfSum_eq_average paritySignature le_two_pow_of_injective_parity)
open RationalMatrixPolyhedron (scaledSlack cast_scaledSlack scaledSlack_nonpos_iff)

variable {m n : ℕ}

/-- Every row value at a same-parity midpoint is the arithmetic average
of the row values at the endpoints. -/
lemma mulVec_intHalfSum_eq_average
    (A : Matrix (Fin m) (Fin n) ℚ)
    (x y : Fin n → ℤ)
    (hparity : ∀ k : Fin n, (x k : ZMod 2) = (y k : ZMod 2)) :
    ∀ i : Fin m,
      (A *ᵥ fun k ↦ (intHalfSum x y k : ℚ)) i =
        (((A *ᵥ fun k ↦ (x k : ℚ)) i) + ((A *ᵥ fun k ↦ (y k : ℚ)) i)) / 2 := by
  intro i
  -- Rewrite the midpoint coordinates first, then move the average through the finite row sum.
  calc
    (A *ᵥ fun k ↦ (intHalfSum x y k : ℚ)) i
        = ∑ k : Fin n, A i k * (intHalfSum x y k : ℚ) := by
            simp [Matrix.mulVec, dotProduct]
    _ = ∑ k : Fin n, A i k * ((((x k : ℚ) + (y k : ℚ)) / 2)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [cast_intHalfSum_eq_average x y hparity k]
    _ = ∑ k : Fin n, (A i k * (x k : ℚ) + A i k * (y k : ℚ)) / 2 := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          ring
    _ = (∑ k : Fin n, (A i k * (x k : ℚ) + A i k * (y k : ℚ))) / 2 := by
          rw [← Finset.sum_div]
    _ = ((∑ k : Fin n, A i k * (x k : ℚ)) + ∑ k : Fin n, A i k * (y k : ℚ)) / 2 := by
          rw [Finset.sum_add_distrib]
    _ = (((A *ᵥ fun k ↦ (x k : ℚ)) i) + ((A *ᵥ fun k ↦ (y k : ℚ)) i)) / 2 := by
          simp [Matrix.mulVec, dotProduct]

/-- Denominator-cleared row slack commutes with the same-parity
midpoint operation by taking arithmetic averages. -/
lemma cast_scaledSlack_intHalfSum_eq_average
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m)
    (x y : Fin n → ℤ)
    (hparity : ∀ k : Fin n, (x k : ZMod 2) = (y k : ZMod 2)) :
    (((scaledSlack A b i (intHalfSum x y) : ℤ) : ℚ)) =
      ((((scaledSlack A b i x : ℤ) : ℚ)) + (((scaledSlack A b i y : ℤ) : ℚ))) / 2 := by
  -- Rewrite every cleared slack as the common denominator times a rational row slack, then use
  -- the midpoint row-average formula.
  rw [cast_scaledSlack, cast_scaledSlack, cast_scaledSlack]
  rw [mulVec_intHalfSum_eq_average A x y hparity i]
  ring

/-- If two witnesses of equal coordinatewise parity exceed distinct relaxed row bounds by one
and satisfy their other bounds, their integer midpoint satisfies all the relaxed bounds. -/
lemma scaledSlack_intHalfSum_le_of_tight_witnesses
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (q : Fin m → ℕ)
    {i j : Fin m}
    (hij : i ≠ j)
    (x y : Fin n → ℤ)
    (hxTight : scaledSlack A b i x = (q i : ℤ) + 1)
    (hxBound : ∀ r : Fin m, r ≠ i → scaledSlack A b r x ≤ (q r : ℤ))
    (hyTight : scaledSlack A b j y = (q j : ℤ) + 1)
    (hyBound : ∀ r : Fin m, r ≠ j → scaledSlack A b r y ≤ (q r : ℤ))
    (hparity : ∀ k : Fin n, (x k : ZMod 2) = (y k : ZMod 2)) :
    ∀ r : Fin m, scaledSlack A b r (intHalfSum x y) ≤ (q r : ℤ) := by
  intro r
  have haverage := cast_scaledSlack_intHalfSum_eq_average A b r x y hparity
  have hdoubleQ :
      (2 : ℚ) * (((scaledSlack A b r (intHalfSum x y) : ℤ) : ℚ)) =
        (((scaledSlack A b r x : ℤ) : ℚ)) +
          (((scaledSlack A b r y : ℤ) : ℚ)) := by
    -- Clear the factor `2` in the rowwise midpoint identity before returning to integers.
    linarith
  have hdouble :
      2 * scaledSlack A b r (intHalfSum x y) =
        scaledSlack A b r x + scaledSlack A b r y := by
    exact_mod_cast hdoubleQ
  by_cases hri : r = i
  · subst r
    have hyAtI : scaledSlack A b i y ≤ (q i : ℤ) := hyBound i hij
    -- At an owned row the average is at most `q_i + 1/2`, hence its integral value is at most
    -- `q_i`.
    omega
  · by_cases hrj : r = j
    · subst r
      have hxAtJ : scaledSlack A b j x ≤ (q j : ℤ) := hxBound j hij.symm
      omega
    · have hxAtR : scaledSlack A b r x ≤ (q r : ℤ) := hxBound r hri
      have hyAtR : scaledSlack A b r y ≤ (q r : ℤ) := hyBound r hrj
      -- Away from the two owned rows both endpoint slacks are already bounded by `q_r`.
      omega

/-- Tight witnesses for an infeasible integer relaxation have pairwise
distinct coordinatewise parity signatures. -/
lemma parity_injective_of_tight_witnesses
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (q : Fin m → ℕ)
    (hinfeasible : ¬ ∃ x : Fin n → ℤ,
      ∀ r : Fin m, scaledSlack A b r x ≤ (q r : ℤ))
    (w : Fin m → (Fin n → ℤ))
    (hw : ∀ i : Fin m,
      scaledSlack A b i (w i) = (q i : ℤ) + 1 ∧
        ∀ r : Fin m, r ≠ i → scaledSlack A b r (w i) ≤ (q r : ℤ)) :
    Function.Injective (fun i : Fin m ↦ paritySignature (w i)) := by
  intro i j hparity
  by_contra hij
  apply hinfeasible
  refine ⟨intHalfSum (w i) (w j), ?_⟩
  -- Equal parity would make the integral midpoint feasible for the supposedly infeasible
  -- relaxation, using the one-unit tightness at the two owned rows.
  exact scaledSlack_intHalfSum_le_of_tight_witnesses A b q hij (w i) (w j)
    (hw i).1 (hw i).2 (hw j).1 (hw j).2 (fun k ↦ congrFun hparity k)

/-- A rational system `A x ≤ b` with no integral solution has at most `2^n` rows if
deleting any single row leaves an integral solution in dimension `n`. -/
theorem row_count_le_two_pow
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hinfeasible :
      ¬ (mixed_integer_feasible_set
          (A.map (Rat.castHom ℝ))
          (fun i : Fin m ↦ (b i : ℝ))
          Finset.univ).Nonempty)
    (hminimal :
      ∀ i : Fin m,
        ∃ x : Fin n → ℤ,
          ∀ j : Fin m, j ≠ i → (A *ᵥ fun k ↦ (x k : ℚ)) j ≤ b j) :
    m ≤ 2 ^ n := by
  classical
  -- Tight witnesses to an infeasible integral relaxation have one-unit gaps, which
  -- allow their same-parity midpoints to satisfy the relaxed bounds.
  have hslackInfeasible :
      ¬ ∃ x : Fin n → ℤ,
        ∀ i : Fin m, scaledSlack A b i x ≤ 0 := by
    intro hfeasible
    rcases hfeasible with ⟨x, hx⟩
    apply hinfeasible
    refine ⟨fun k ↦ (x k : ℝ), ?_⟩
    rw [mem_mixed_integer_feasible_set_iff]
    refine ⟨?_, ?_⟩
    · intro i
      have hrowQ : (A *ᵥ fun k ↦ (x k : ℚ)) i ≤ b i :=
        (scaledSlack_nonpos_iff A b i x).1 (hx i)
      have hrowR :
          (((A *ᵥ fun k ↦ (x k : ℚ)) i : ℚ) : ℝ) ≤ (b i : ℝ) := by
        exact_mod_cast hrowQ
      simpa [Matrix.mulVec, dotProduct] using hrowR
    · intro k hk
      exact ⟨x k, rfl⟩
  have hslackDeleted :
      ∀ i : Fin m, ∃ x : Fin n → ℤ,
        ∀ j : Fin m, j ≠ i → scaledSlack A b j x ≤ 0 := by
    intro i
    rcases hminimal i with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro j hji
    -- Translate every retained rational inequality into its nonpositive integral slack form.
    exact (scaledSlack_nonpos_iff A b j x).2 (hx j hji)
  obtain ⟨q, hqInfeasible, htight⟩ :=
    IntegerSlack.exists_infeasible_relaxation_with_tight_witnesses
      (fun i x ↦ scaledSlack A b i x) hslackInfeasible hslackDeleted
  choose w hwTight hwBound using htight
  have hwSpec :
      ∀ i : Fin m,
        scaledSlack A b i (w i) = (q i : ℤ) + 1 ∧
          ∀ r : Fin m, r ≠ i → scaledSlack A b r (w i) ≤ (q r : ℤ) := by
    intro i
    exact ⟨hwTight i, hwBound i⟩
  have hparityInjective :
      Function.Injective (fun i : Fin m ↦ paritySignature (w i)) :=
    parity_injective_of_tight_witnesses A b q hqInfeasible w hwSpec
  -- Inject the rows into the `2^n` coordinatewise parity signatures.
  exact le_two_pow_of_injective_parity
    (fun i : Fin m ↦ paritySignature (w i)) hparityInjective

end IntegerHelly
