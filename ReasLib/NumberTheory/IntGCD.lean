/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Integer linear combinations and the greatest common divisor

The equation `a * x + b * y = c` has an integer solution exactly when the gcd
of `a` and `b` divides `c`. For a nonzero pair, the gcd is the least positive
value of such a linear combination. Bézout coefficients also give a
determinant-one integer matrix that sends the row `[a, b]` to `[gcd(a, b), 0]`
by right multiplication.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 1.5 and 1.6.
-/

public section

open scoped Matrix
open Matrix

namespace ReasLib.IntGCD

/- EXACT_SOURCE_LABEL: Books/IntegerProgramming_Conforti_2014/Integer/Chapters/Chap01/section_1_6/ch1_sec1_6_theorem_1_16.lean -/
/-- For integers `a`, `b`, and `c`, the equation `a * x + b * y = c` has an
integer solution exactly when the integer gcd of `a` and `b` divides `c`. -/
theorem existsMulAddMulEq_iff_intGcdDvd (a b c : ℤ) :
    (∃ x y : ℤ, a * x + b * y = c) ↔ ((Int.gcd a b : ℤ) ∣ c) := by
  simpa [Int.coe_gcd, eq_comm] using
    ((gcd_dvd_iff_exists a b : gcd a b ∣ c ↔ ∃ x y, c = a * x + b * y)).symm

/-- For integers `a` and `b` with `(a, b) ≠ (0, 0)`, the positive values represented by
an integer linear combination form a set of natural numbers with least element `Int.gcd a b`.
The set is `{n : ℕ | 0 < n ∧ ∃ x y : ℤ, (n : ℤ) = a * x + b * y}`. -/
theorem gcd_isLeast_positiveLinearCombination
    (a b : ℤ)
    (h_nonzero : (a, b) ≠ (0, 0)) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ x y : ℤ, (n : ℤ) = a * x + b * y} (Int.gcd a b) := by
  have h_coordinate : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      intro hb
      apply h_nonzero
      rw [ha, hb]
    · exact Or.inl ha
  have h_gcd_pos : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr h_coordinate
  simp_rw [← Int.gcd_dvd_iff]
  constructor
  · exact ⟨h_gcd_pos, dvd_refl (Int.gcd a b)⟩
  · simp only [lowerBounds, Set.mem_ofPred_eq, and_imp]
    exact fun n hn_pos hn_dvd ↦ Nat.le_of_dvd hn_pos hn_dvd

/-- A pair of integers that are not both zero has nonzero integer-cast gcd. -/
private lemma gcdIntCast_ne_zero_of_not_both_zero
    (a b : ℤ) (hnot : a ≠ 0 ∨ b ≠ 0) : (Int.gcd a b : ℤ) ≠ 0 := by
  -- A zero cast forces the natural gcd, and hence both inputs, to vanish.
  intro hg
  have hgNat : Int.gcd a b = 0 := by
    exact_mod_cast hg
  obtain ⟨ha, hb⟩ := Int.gcd_eq_zero_iff.mp hgNat
  exact hnot.elim (fun hne ↦ hne ha) (fun hne ↦ hne hb)

/-- The Bézout completion sends an integer row to its gcd row. -/
private lemma bezoutCompletionVecMul (a b : ℤ) :
    let g : ℤ := Int.gcd a b
    (![a, b] : Fin 2 → ℤ) ᵥ*
        !![Int.gcdA a b, -(b / g); Int.gcdB a b, a / g] = ![g, 0] := by
  -- The divisibility identities normalize the second coordinate to a cancelling cross term.
  dsimp only
  have ha : (Int.gcd a b : ℤ) * (a / (Int.gcd a b : ℤ)) = a := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have hb : (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) = b := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  have hfirst : a * Int.gcdA a b + b * Int.gcdB a b = (Int.gcd a b : ℤ) :=
    (Int.gcd_eq_gcd_ab a b).symm
  have hsecond :
      a * -(b / (Int.gcd a b : ℤ)) + b * (a / (Int.gcd a b : ℤ)) = 0 := by
    calc
      a * -(b / (Int.gcd a b : ℤ)) + b * (a / (Int.gcd a b : ℤ)) =
          -((Int.gcd a b : ℤ) * (a / (Int.gcd a b : ℤ))) *
              (b / (Int.gcd a b : ℤ)) +
            ((Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ))) *
              (a / (Int.gcd a b : ℤ)) := by
                rw [ha, hb]
                ring
      _ = 0 := by ring
  -- Extensionality reduces the row equality to the two scalar identities above.
  ext i
  fin_cases i
  · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hfirst
  · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hsecond

/-- The Bézout completion of a pair of integers that are not both zero has determinant one. -/
private lemma bezoutCompletionDet
    (a b : ℤ) (hnot : a ≠ 0 ∨ b ≠ 0) :
    let g : ℤ := Int.gcd a b
    Matrix.det !![Int.gcdA a b, -(b / g); Int.gcdB a b, a / g] = 1 := by
  -- Dividing both inputs by their nonzero gcd turns Bézout's identity into determinant one.
  dsimp only
  have hg : (Int.gcd a b : ℤ) ≠ 0 :=
    gcdIntCast_ne_zero_of_not_both_zero a b hnot
  have ha : (Int.gcd a b : ℤ) * (a / (Int.gcd a b : ℤ)) = a := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have hb : (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) = b := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  have hnormalized :
      Int.gcdA a b * (a / (Int.gcd a b : ℤ)) +
          (b / (Int.gcd a b : ℤ)) * Int.gcdB a b = 1 := by
    apply mul_left_cancel₀ hg
    calc
      (Int.gcd a b : ℤ) *
          (Int.gcdA a b * (a / (Int.gcd a b : ℤ)) +
            (b / (Int.gcd a b : ℤ)) * Int.gcdB a b) =
          ((Int.gcd a b : ℤ) * (a / (Int.gcd a b : ℤ))) * Int.gcdA a b +
            ((Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ))) * Int.gcdB a b := by ring
      _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [ha, hb]
      _ = (Int.gcd a b : ℤ) := (Int.gcd_eq_gcd_ab a b).symm
      _ = (Int.gcd a b : ℤ) * 1 := by ring
  calc
    Matrix.det !![Int.gcdA a b, -(b / (Int.gcd a b : ℤ));
        Int.gcdB a b, a / (Int.gcd a b : ℤ)] =
        Int.gcdA a b * (a / (Int.gcd a b : ℤ)) +
          (b / (Int.gcd a b : ℤ)) * Int.gcdB a b := by
            rw [Matrix.det_fin_two_of]
            ring
    _ = 1 := hnormalized

/-- For integers `a` and `b` that are not both zero, there is an invertible integer
matrix whose right action sends the row `![a, b]` to `![(Int.gcd a b : ℤ), 0]`. -/
theorem existsGLTwoVecMul_eq_gcd_zero
    (a b : ℤ)
    (hnot : a ≠ 0 ∨ b ≠ 0) :
    ∃ T : GL (Fin 2) ℤ,
      (![a, b] : Fin 2 → ℤ) ᵥ* (T : Matrix (Fin 2) (Fin 2) ℤ) = ![(Int.gcd a b : ℤ), 0] := by
  -- The determinant interface packages the explicit completion as an invertible matrix.
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    !![Int.gcdA a b, -(b / (Int.gcd a b : ℤ));
       Int.gcdB a b, a / (Int.gcd a b : ℤ)]
  have hdet : Matrix.det M = 1 := by
    exact bezoutCompletionDet a b hnot
  have hunit : IsUnit (Matrix.det M) := by
    rw [hdet]
    exact isUnit_one
  refine ⟨Matrix.GeneralLinearGroup.mk'' M hunit, ?_⟩
  -- Its underlying matrix is `M`, whose row action was computed independently.
  exact bezoutCompletionVecMul a b


end ReasLib.IntGCD

end
