/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ZeroOne
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Signed-unit descriptions of binary feasible sets

Every real linear inequality system has a description with exactly the same
feasible binary vectors and coefficients in `{-1, 0, 1}`. The construction
uses one inequality per excluded binary pattern, with that pattern as the
unique violating binary vector. A redundant zero row gives a description
with at least one inequality even when every binary vector is feasible.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.14.
-/

open scoped BigOperators

public section

namespace ReasLib.Optimization.IntegerProgramming

/-- A real matrix has signed unit entries when every entry is `-1`, `0`, or `1`. -/
def has_signed_unit_entries {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, D i j = -1 ∨ D i j = 0 ∨ D i j = 1

private def boolPatternPoint {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if σ i then 1 else 0

private def signedSeparatorCoeff {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if σ i then 1 else -1

private lemma sum_boolPatternPoint_eq_card {n : ℕ} (σ : Fin n → Bool) :
    ∑ i : Fin n, boolPatternPoint σ i =
      ((Finset.univ.filter fun i ↦ σ i).card : ℝ) := by
  unfold boolPatternPoint
  exact Finset.sum_boole (R := ℝ) (fun i : Fin n ↦ σ i) Finset.univ

private lemma boolPatternPoint_eq_self_of_isZeroOne {n : ℕ} {x : Fin n → ℝ}
    (hx : is_zero_one_vector x) :
    boolPatternPoint (fun i ↦ x i = 1) = x := by
  funext i
  rcases is_zero_one_vector.apply hx i with hxi | hxi
  · simp [boolPatternPoint, hxi]
  · simp [boolPatternPoint, hxi]

private lemma signedSeparatorTerm_le_indicator {n : ℕ} (σ : Fin n → Bool) {x : Fin n → ℝ}
    (hx : is_zero_one_vector x) (i : Fin n) :
    signedSeparatorCoeff σ i * x i ≤ boolPatternPoint σ i := by
  rcases is_zero_one_vector.apply hx i with hxi | hxi <;>
    by_cases hσ : σ i <;>
    simp [signedSeparatorCoeff, boolPatternPoint, hxi, hσ]

private lemma signedSeparatorTerm_le_indicator_sub_one_of_ne {n : ℕ} (σ : Fin n → Bool)
    {x : Fin n → ℝ} (hx : is_zero_one_vector x) {i : Fin n}
    (hneq : x i ≠ boolPatternPoint σ i) :
    signedSeparatorCoeff σ i * x i ≤ boolPatternPoint σ i - 1 := by
  by_cases hσ : σ i
  · have hxi : x i = 0 := by
      rcases is_zero_one_vector.apply hx i with hzero | hone
      · exact hzero
      · exfalso
        exact hneq (by simp [boolPatternPoint, hσ, hone])
    simp [signedSeparatorCoeff, boolPatternPoint, hσ, hxi]
  · have hxi : x i = 1 := by
      rcases is_zero_one_vector.apply hx i with hzero | hone
      · exfalso
        exact hneq (by simp [boolPatternPoint, hσ, hzero])
      · exact hone
    simp [signedSeparatorCoeff, boolPatternPoint, hσ, hxi]

private lemma signedSeparatorValue_le_bound_of_ne {n : ℕ} (σ : Fin n → Bool) {x : Fin n → ℝ}
    (hx : is_zero_one_vector x) (hneq : x ≠ boolPatternPoint σ) :
    ∑ i : Fin n, signedSeparatorCoeff σ i * x i ≤
      ((Finset.univ.filter fun i ↦ σ i).card : ℝ) - 1 := by
  have hmismatch : ∃ j : Fin n, x j ≠ boolPatternPoint σ j := by
    by_contra hno
    apply hneq
    funext j
    by_contra hj
    exact hno ⟨j, hj⟩
  rcases hmismatch with ⟨j, hj⟩
  have hrest :
      (Finset.univ.erase j).sum (fun i : Fin n ↦ signedSeparatorCoeff σ i * x i) ≤
        (Finset.univ.erase j).sum (fun i : Fin n ↦ boolPatternPoint σ i) := by
    exact Finset.sum_le_sum fun i hi ↦ signedSeparatorTerm_le_indicator σ hx i
  have hj' :
      signedSeparatorCoeff σ j * x j ≤ boolPatternPoint σ j - 1 :=
    signedSeparatorTerm_le_indicator_sub_one_of_ne σ hx hj
  calc
    ∑ i : Fin n, signedSeparatorCoeff σ i * x i
        = (Finset.univ.erase j).sum (fun i : Fin n ↦ signedSeparatorCoeff σ i * x i) +
            signedSeparatorCoeff σ j * x j := by
            symm
            exact Finset.sum_erase_add (s := Finset.univ) (f := fun i : Fin n ↦
              signedSeparatorCoeff σ i * x i) (Finset.mem_univ j)
    _ ≤ (Finset.univ.erase j).sum (fun i : Fin n ↦ boolPatternPoint σ i) +
          (boolPatternPoint σ j - 1) := by
      exact add_le_add hrest hj'
    _ = ((Finset.univ.erase j).sum (fun i : Fin n ↦ boolPatternPoint σ i) +
          boolPatternPoint σ j) - 1 := by
      ring
    _ = ∑ i : Fin n, boolPatternPoint σ i - 1 := by
      rw [Finset.sum_erase_add (s := Finset.univ) (f := boolPatternPoint σ) (Finset.mem_univ j)]
    _ = ((Finset.univ.filter fun i ↦ σ i).card : ℝ) - 1 := by
      rw [sum_boolPatternPoint_eq_card]

private lemma signedSeparatorValue_at_pattern {n : ℕ} (σ : Fin n → Bool) :
    ∑ i : Fin n, signedSeparatorCoeff σ i * boolPatternPoint σ i =
      ((Finset.univ.filter fun i ↦ σ i).card : ℝ) := by
  calc
    ∑ i : Fin n, signedSeparatorCoeff σ i * boolPatternPoint σ i
        = ∑ i : Fin n, boolPatternPoint σ i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hσ : σ i <;> simp [signedSeparatorCoeff, boolPatternPoint, hσ]
    _ = ((Finset.univ.filter fun i ↦ σ i).card : ℝ) := by
      rw [sum_boolPatternPoint_eq_card]

/-- Every real `0,1` feasible set cut out by `Ax ≤ b` admits an equivalent
system with matrix entries in `{ -1, 0, 1 }`. -/
theorem zero_one_set_has_signed_unit_matrix_representation
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃ p : ℕ, ∃ D : Matrix (Fin p) (Fin n) ℝ, ∃ d : Fin p → ℝ,
      has_signed_unit_entries D ∧
        {x : Fin n → ℝ | is_zero_one_vector x ∧ A.mulVec x ≤ b} =
          {x : Fin n → ℝ | is_zero_one_vector x ∧ D.mulVec x ≤ d} := by
  classical
  let BadPattern := {σ : Fin n → Bool // ¬ A.mulVec (boolPatternPoint σ) ≤ b}
  let p : ℕ := Fintype.card BadPattern
  let e : BadPattern ≃ Fin p := Fintype.equivFin BadPattern
  let D : Matrix (Fin p) (Fin n) ℝ := fun i j ↦ signedSeparatorCoeff (e.symm i).1 j
  let d : Fin p → ℝ := fun i ↦ ((Finset.univ.filter fun j ↦ (e.symm i).1 j).card : ℝ) - 1
  refine ⟨p, D, d, ?_, ?_⟩
  · intro i j
    by_cases hσ : (e.symm i).1 j
    · right
      right
      simp [D, signedSeparatorCoeff, hσ]
    · left
      simp [D, signedSeparatorCoeff, hσ]
  · ext x
    constructor
    · intro hx
      rcases hx with ⟨hx01, hAx⟩
      refine ⟨hx01, ?_⟩
      intro i
      let σ : BadPattern := e.symm i
      have hneq : x ≠ boolPatternPoint σ.1 := by
        intro hEq
        exact σ.2 (by simpa [σ, hEq] using hAx)
      have hsep :
          ∑ j : Fin n, signedSeparatorCoeff σ.1 j * x j ≤
            ((Finset.univ.filter fun j ↦ σ.1 j).card : ℝ) - 1 :=
        signedSeparatorValue_le_bound_of_ne σ.1 hx01 hneq
      simpa [D, d, Matrix.mulVec, dotProduct, σ] using hsep
    · intro hx
      rcases hx with ⟨hx01, hDx⟩
      refine ⟨hx01, ?_⟩
      by_contra hAx
      let σx : Fin n → Bool := fun i ↦ x i = 1
      have hxPattern : boolPatternPoint σx = x :=
        boolPatternPoint_eq_self_of_isZeroOne hx01
      let σbad : BadPattern := ⟨σx, by simpa [σx, hxPattern] using hAx⟩
      have hrow :
          ∑ j : Fin n, signedSeparatorCoeff σx j * x j ≤
            ((Finset.univ.filter fun j ↦ σx j).card : ℝ) - 1 := by
        simpa [D, d, Matrix.mulVec, dotProduct, σx, σbad] using hDx (e σbad)
      have hself :
          ∑ j : Fin n, signedSeparatorCoeff σx j * x j =
            ((Finset.univ.filter fun j ↦ σx j).card : ℝ) := by
        simpa [σx, hxPattern] using signedSeparatorValue_at_pattern σx
      linarith

/-- A real linear system with signed unit entries admits a signed-unit system with at least
one row and the same solution set on all real vectors. -/
private lemma signed_unit_system_has_positive_row_representation
    {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (hD : has_signed_unit_entries D) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ E : Matrix (Fin q) (Fin n) ℝ, ∃ e : Fin q → ℝ,
      has_signed_unit_entries E ∧
        {x : Fin n → ℝ | D.mulVec x ≤ d} = {x : Fin n → ℝ | E.mulVec x ≤ e} := by
  by_cases hp : p = 0
  · -- An empty system is equivalent to the single tautological inequality `0 ≤ 0`.
    subst p
    let E : Matrix (Fin 1) (Fin n) ℝ := 0
    let e : Fin 1 → ℝ := 0
    have hq : 1 ≤ 1 := le_rfl
    have hE : has_signed_unit_entries E := by
      intro i j
      right
      left
      simp only [E, Matrix.zero_apply]
    have hsystems :
        {x : Fin n → ℝ | D.mulVec x ≤ d} = {x : Fin n → ℝ | E.mulVec x ≤ e} := by
      ext x
      constructor
      · intro hx i
        simp only [E, e, Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.zero_apply,
          zero_mul, Finset.sum_const_zero, le_refl]
      · intro hx i
        exact Fin.elim0 i
    exact ⟨1, hq, E, e, hE, hsystems⟩
  · -- A nonempty system already has a positive row count, so retain it unchanged.
    have hq : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    have hsystems :
        {x : Fin n → ℝ | D.mulVec x ≤ d} = {x : Fin n → ℝ | D.mulVec x ≤ d} := rfl
    exact ⟨p, hq, D, d, hD, hsystems⟩

/-- For a real system `A x ≤ b`, there is a system `D x ≤ d` with at least one inequality
and all matrix entries in `{-1, 0, 1}` that has exactly the same feasible binary vectors. -/
theorem zero_one_system_has_signed_unit_representation
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃ p : ℕ, ∃ h_p : 1 ≤ p, ∃ D : Matrix (Fin p) (Fin n) ℝ, ∃ d : Fin p → ℝ,
      (∀ i j, D i j = -1 ∨ D i j = 0 ∨ D i j = 1) ∧
        ({x : Fin n → ℝ | is_zero_one_vector x} ∩ {x : Fin n → ℝ | A.mulVec x ≤ b}) =
          ({x : Fin n → ℝ | is_zero_one_vector x} ∩ {x : Fin n → ℝ | D.mulVec x ≤ d}) := by
  -- Obtain a signed-unit description with an unrestricted row count.
  rcases zero_one_set_has_signed_unit_matrix_representation A b with
    ⟨p, D, d, hD, hrepresentation⟩
  -- Pad only the degenerate zero-row case, preserving the represented linear-system set.
  rcases signed_unit_system_has_positive_row_representation D d hD with
    ⟨q, hq, E, e, hE, hsystems⟩
  have hrepresentationIntersection :
      ({x : Fin n → ℝ | is_zero_one_vector x} ∩ {x : Fin n → ℝ | A.mulVec x ≤ b}) =
        ({x : Fin n → ℝ | is_zero_one_vector x} ∩ {x : Fin n → ℝ | D.mulVec x ≤ d}) := by
    exact hrepresentation
  have hpaddedIntersection :
      ({x : Fin n → ℝ | is_zero_one_vector x} ∩ {x : Fin n → ℝ | D.mulVec x ≤ d}) =
        ({x : Fin n → ℝ | is_zero_one_vector x} ∩ {x : Fin n → ℝ | E.mulVec x ≤ e}) := by
    exact congrArg (fun s : Set (Fin n → ℝ) ↦ {x | is_zero_one_vector x} ∩ s) hsystems
  have hentries : ∀ i j, E i j = -1 ∨ E i j = 0 ∨ E i j = 1 := hE
  have hfinal :
      ({x : Fin n → ℝ | is_zero_one_vector x} ∩ {x : Fin n → ℝ | A.mulVec x ≤ b}) =
        ({x : Fin n → ℝ | is_zero_one_vector x} ∩ {x : Fin n → ℝ | E.mulVec x ≤ e}) :=
    hrepresentationIntersection.trans hpaddedIntersection
  -- The padded witnesses now satisfy both the positivity and entrywise signed-unit requirements.
  exact ⟨q, hq, E, e, hentries, hfinal⟩

end ReasLib.Optimization.IntegerProgramming

end
