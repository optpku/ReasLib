/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# The consecutive-ones property

An integer matrix has the consecutive-ones property when the columns with entry
one in each row form an interval or are empty. Restricting to a subset of columns
in their original order preserves the property.

The exhaustive Boolean tester checks rows and triples of column indices. Its
correctness and polynomial bounds on callback visits are proved in terms of
the matrix dimensions.
-/

public section

namespace Matrix

variable {m n : ℕ}

/-- An integer matrix has the consecutive `1`s property when, in every row, each entry between two
`1`s is again `1`. -/
@[expose] def HasConsecutiveOnesProperty (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i j l, j < l → A i j = 1 → A i l = 1 →
    ∀ k, j ≤ k → k ≤ l → A i k = 1

/-- A Boolean tester for the consecutive `1`s property, implemented by exhaustive search over rows
and column triples. -/
@[expose] def consecutiveOnesTest (A : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  List.all (List.finRange m) fun i ↦
    List.all (List.finRange n) fun j ↦
      List.all (List.finRange n) fun l ↦
        if j < l ∧ A i j = 1 ∧ A i l = 1 then
          List.all (List.finRange n) fun k ↦
            if j ≤ k ∧ k ≤ l then
              decide (A i k = 1)
            else
              true
        else
          true

/-- The tester accepts exactly the matrices with the consecutive `1`s property. -/
theorem consecutiveOnesTest_spec
    (A : Matrix (Fin m) (Fin n) ℤ) :
    A.consecutiveOnesTest = true ↔ A.HasConsecutiveOnesProperty := by
  constructor
  · intro h i j l hj hAj hAl k hjk hkl
    -- Peel the exhaustive Boolean search one loop at a time until the guarded `k`-loop remains.
    unfold consecutiveOnesTest at h
    have hi := List.all_eq_true.mp h i (by simp)
    have hj' := List.all_eq_true.mp hi j (by simp)
    have hl := List.all_eq_true.mp hj' l (by simp)
    have hkLoop :
        (List.finRange n).all
            (fun k ↦ if j ≤ k ∧ k ≤ l then decide (A i k = 1) else true) = true := by
      simpa [hj, hAj, hAl] using hl
    have hk' := List.all_eq_true.mp hkLoop k (by simp)
    simpa [hjk, hkl] using hk'
  · intro h
    -- Build the nested Boolean certificate directly from the mathematical
    -- interval-closure property.
    unfold consecutiveOnesTest
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    apply List.all_eq_true.mpr
    intro l hl
    by_cases hguard : j < l ∧ A i j = 1 ∧ A i l = 1
    · rcases hguard with ⟨hjl, hAj, hAl⟩
      have hkLoop :
          (List.finRange n).all
              (fun k ↦ if j ≤ k ∧ k ≤ l then decide (A i k = 1) else true) = true := by
        apply List.all_eq_true.mpr
        intro k hk
        by_cases hjk : j ≤ k ∧ k ≤ l
        · rcases hjk with ⟨hjk', hkl⟩
          simpa [hjk', hkl] using h i j l hjl hAj hAl k hjk' hkl
        · simp [hjk]
      simpa [hjl, hAj, hAl] using hkLoop
    · simp [hguard]

/-- Restricting a consecutive-ones matrix to columns in increasing ambient order preserves the
consecutive-ones property. -/
lemma HasConsecutiveOnesProperty.submatrix_orderEmbOfFin
    {k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hconsecutive : A.HasConsecutiveOnesProperty)
    (s : Finset (Fin n))
    (hs : s.card = k) :
    (A.submatrix id (s.orderEmbOfFin hs)).HasConsecutiveOnesProperty := by
  intro i j l hj hAj hAl t hjt htl
  -- The sorted column enumeration is increasing, so interval containment is preserved.
  have hjl :
      s.orderEmbOfFin hs j < s.orderEmbOfFin hs l :=
    (s.orderEmbOfFin hs).strictMono hj
  have hjt' :
      s.orderEmbOfFin hs j ≤ s.orderEmbOfFin hs t :=
    (s.orderEmbOfFin hs).monotone hjt
  have htl' :
      s.orderEmbOfFin hs t ≤ s.orderEmbOfFin hs l :=
    (s.orderEmbOfFin hs).monotone htl
  simpa [Matrix.submatrix_apply] using
    hconsecutive i (s.orderEmbOfFin hs j) (s.orderEmbOfFin hs l) hjl hAj hAl
      (s.orderEmbOfFin hs t) hjt' htl'

/-- If the columns carrying a one in a row form a nonempty set, the consecutive-ones property
identifies that set with the closed interval between its minimum and maximum. -/
lemma rowOnes_eq_Icc_of_consecutiveOnes
    {k : ℕ}
    (B : Matrix (Fin m) (Fin k) ℤ)
    (hconsecutive : B.HasConsecutiveOnesProperty)
    (i : Fin m)
    (S : Finset (Fin k))
    (hS : S = Finset.univ.filter fun j : Fin k ↦ B i j = 1)
    (hNonempty : S.Nonempty) :
    S = Finset.Icc (S.min' hNonempty) (S.max' hNonempty) := by
  let a := S.min' hNonempty
  let b := S.max' hNonempty
  ext j
  constructor
  · intro hj
    -- Every support element lies between the support minimum and maximum.
    refine Finset.mem_Icc.mpr ?_
    constructor
    · simpa [a] using Finset.min'_le S j hj
    · simpa [b] using Finset.le_max' S j hj
  · intro hj
    rcases Finset.mem_Icc.mp hj with ⟨hjmin, hjmax⟩
    by_cases hab : a = b
    · -- In the singleton case, the interval point is forced to be the unique support element.
      have hEq : j = a := by
        apply le_antisymm
        · simpa [a, b, hab] using hjmax
        · simpa [a] using hjmin
      have haMem : a ∈ S := by
        simpa [a] using Finset.min'_mem S hNonempty
      simpa [hEq] using haMem
    · -- Otherwise the consecutive-ones property fills every point between the support endpoints.
      have hab_le : a ≤ b := by
        simpa [a, b] using Finset.min'_le_max' S hNonempty
      have hab_lt : a < b := lt_of_le_of_ne hab_le hab
      have haMem : a ∈ S := by
        simpa [a] using Finset.min'_mem S hNonempty
      have hbMem : b ∈ S := by
        simpa [b] using Finset.max'_mem S hNonempty
      have haOne : B i a = 1 := by
        rw [hS] at haMem
        exact (Finset.mem_filter.mp haMem).2
      have hbOne : B i b = 1 := by
        rw [hS] at hbMem
        exact (Finset.mem_filter.mp hbMem).2
      rw [hS]
      refine Finset.mem_filter.mpr ?_
      refine ⟨by simp, hconsecutive i a b hab_lt haOne hbOne j ?_ ?_⟩
      · simpa [a] using hjmin
      · simpa [b] using hjmax

/-- The budget for innermost callbacks in the exhaustive consecutive-ones tester. There are at
most four nested iterations over rows and columns, with at most one entry test in each innermost
callback. The guards and short-circuiting can reduce the number of callbacks and entry tests. -/
@[expose] def consecutiveOnesTestOperationCount (m n : ℕ) : ℕ :=
  m * n ^ 3

/-- The exhaustive Boolean tester recognizes consecutive ones in every integer matrix, and its
innermost callback budget is bounded uniformly by a polynomial in the sum of the dimensions. -/
theorem consecutiveOnesTest_polynomial :
    ∃ p : Polynomial ℕ,
      (∀ m n (A : Matrix (Fin m) (Fin n) ℤ),
        A.consecutiveOnesTest = true ↔ A.HasConsecutiveOnesProperty) ∧
      ∀ m n, consecutiveOnesTestOperationCount m n ≤ p.eval (m + n) := by
  -- Use the quartic polynomial `(X)^4` as a coarse upper bound on the triple loop count.
  refine Exists.intro (Polynomial.X ^ 4) ?_
  constructor
  · intro m n A
    exact A.consecutiveOnesTest_spec
  · intro m n
    -- Compare each factor with `m + n`, then evaluate `X ^ 4` at `m + n`.
    unfold consecutiveOnesTestOperationCount
    have hm : m ≤ m + n := Nat.le_add_right m n
    have hn : n ≤ m + n := Nat.le_add_left n m
    have hn2 : n ^ 2 ≤ (m + n) ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul hn hn
    have hn3 : n ^ 3 ≤ (m + n) ^ 3 := by
      simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul hn2 hn
    have hmul : m * n ^ 3 ≤ (m + n) * (m + n) ^ 3 :=
      Nat.mul_le_mul hm hn3
    have hpow : (m + n) * (m + n) ^ 3 = (m + n) ^ 4 := by
      simp [pow_succ, Nat.mul_comm]
    calc
      m * n ^ 3 ≤ (m + n) * (m + n) ^ 3 := hmul
      _ = (m + n) ^ 4 := hpow
      _ = (Polynomial.X ^ 4).eval (m + n) := by
        simp [Polynomial.eval_pow, Polynomial.eval_X]

/-- The budget for callback visits across all four successive list traversals in the
consecutive-ones tester. The row callback is visited at most once per row. The first endpoint,
second endpoint, and interior callbacks contribute at most one, two, and three factors of the
number of columns per row, respectively. Only the second endpoint and interior callbacks test
matrix entries. Guards and short-circuiting can only reduce the number of visits. -/
@[expose] def consecutiveOnesTestVisitBound (m n : ℕ) : ℕ :=
  m * (1 + n + n ^ 2 + n ^ 3)

/-- The full callback budget is bounded by four times the fourth power of one plus the sum
of the matrix dimensions. -/
theorem consecutiveOnesTestVisitBound_le (m n : ℕ) :
    consecutiveOnesTestVisitBound m n ≤ 4 * (m + n + 1) ^ 4 := by
  let s := m + n + 1
  have hm : m ≤ s := by dsimp [s]; omega
  have hn : n ≤ s := by dsimp [s]; omega
  have h₁ : 1 ≤ s := by dsimp [s]; omega
  have hp₁ : 1 ≤ s ^ 3 := by
    simpa using Nat.pow_le_pow_left h₁ 3
  have hp₂ : n ≤ s ^ 3 := by
    calc
      n ≤ s := hn
      _ = s * 1 ^ 2 := by simp
      _ ≤ s * s ^ 2 := Nat.mul_le_mul (Nat.le_refl _) (Nat.pow_le_pow_left h₁ 2)
      _ = s ^ 3 := by ring
  have hp₃ : n ^ 2 ≤ s ^ 3 := by
    calc
      n ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hn 2
      _ = s ^ 2 * 1 := by simp
      _ ≤ s ^ 2 * s := Nat.mul_le_mul (Nat.le_refl _) h₁
      _ = s ^ 3 := by ring
  have hp₄ : n ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left hn 3
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp₁ hp₂) hp₃) hp₄
  calc
    consecutiveOnesTestVisitBound m n ≤ s * (s ^ 3 + s ^ 3 + s ^ 3 + s ^ 3) :=
      Nat.mul_le_mul hm hsum
    _ = 4 * s ^ 4 := by ring

end Matrix
