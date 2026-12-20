/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import ReasLib.Optimization.Problems.Decision

/-!
# Boolean satisfiability and linear clause inequalities

A satisfiability instance is a finite family of clauses of positive and
negative literals. A Boolean assignment satisfies a clause when at
least one literal is true. For its binary integer encoding, the number
of true literals is the signed clause objective plus the number of
negative literals. Thus the clause is satisfied exactly when the signed
objective is at least one minus that count. The module packages SAT as
a decision problem whose size counts variables, clauses, and literal
occurrences.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 2.5.
-/

open scoped BigOperators

public section

namespace SAT

/-- A SAT literal in the variables `x_1, ..., x_n` is either a positive occurrence `x_j` or a
negative occurrence `¬x_j`. -/
inductive Literal (n : ℕ)
  | pos : Fin n → Literal n
  | neg : Fin n → Literal n
deriving DecidableEq, Repr

/-- A SAT clause in `n` variables is a finite family of literals. -/
abbrev Clause (n : ℕ) := Finset (Literal n)

/-- A SAT instance consists of a finite family of clauses in finitely many variables. -/
structure Instance where
  n : ℕ
  m : ℕ
  clauses : Fin m → Clause n

namespace Instance

/-- Build a SAT instance from an explicit row-indexed clause family. -/
@[expose] def ofClauses {n m : ℕ} (clauses : Fin m → Clause n) : SAT.Instance where
  n := n
  m := m
  clauses := clauses

/-- The variable count of `SAT.Instance.ofClauses clauses` is the ambient `n`. -/
theorem ofClauses_n {n m : ℕ} (clauses : Fin m → Clause n) :
    (SAT.Instance.ofClauses clauses).n = n := by
  -- Unfolding `ofClauses` exposes the stored variable count directly.
  rfl

/-- The clause count of `SAT.Instance.ofClauses clauses` is the ambient `m`. -/
theorem ofClauses_m {n m : ℕ} (clauses : Fin m → Clause n) :
    (SAT.Instance.ofClauses clauses).m = m := by
  -- Unfolding `ofClauses` exposes the stored clause count directly.
  rfl

end Instance

namespace Literal

/-- A literal is satisfied by a Boolean assignment when the corresponding truth value matches the
literal sign. -/
def satisfiedBy {n : ℕ} (l : Literal n) (τ : Fin n → Bool) : Prop :=
  match l with
  | .pos j => τ j = true
  | .neg j => τ j = false

/-- A positive literal is satisfied exactly when the underlying variable is assigned `true`. -/
theorem satisfiedBy_pos_iff {n : ℕ} (τ : Fin n → Bool) (j : Fin n) :
    (Literal.pos j).satisfiedBy τ ↔ τ j = true := by
  -- The positive case is exactly the defining branch of `Literal.satisfiedBy`.
  rfl

/-- A negative literal is satisfied exactly when the underlying variable is assigned `false`. -/
theorem satisfiedBy_neg_iff {n : ℕ} (τ : Fin n → Bool) (j : Fin n) :
    (Literal.neg j).satisfiedBy τ ↔ τ j = false := by
  -- The negative case is exactly the defining branch of `Literal.satisfiedBy`.
  rfl

end Literal

namespace Clause

/-- A clause is satisfied by a Boolean assignment when one of its literals is satisfied. -/
def satisfiedBy {n : ℕ} (C : Clause n) (τ : Fin n → Bool) : Prop :=
  ∃ l ∈ C, l.satisfiedBy τ

/-- Expanding `C.satisfiedBy τ` yields the existential over satisfied literals in `C`. -/
theorem satisfiedBy_iff_exists_mem {n : ℕ} (C : Clause n) (τ : Fin n → Bool) :
    C.satisfiedBy τ ↔ ∃ l ∈ C, l.satisfiedBy τ := by
  -- This theorem is the definitional expansion of clause satisfaction.
  rfl

/-- The number of negative literals in the clause `C`. -/
def negativeCount {n : ℕ} (C : Clause n) : ℕ :=
  Finset.sum C fun l ↦
    match l with
    | .pos _ => 0
    | .neg _ => 1

/-- The number of negative literals in a clause never exceeds the
number of literals in that clause. -/
theorem negativeCount_le_card {n : ℕ} (C : SAT.Clause n) :
    C.negativeCount ≤ C.card := by
  -- Each clause literal contributes either `0` or `1` to `negativeCount`.
  unfold SAT.Clause.negativeCount
  have hsum :
      Finset.sum C (fun l ↦ match l with
        | SAT.Literal.pos _ => 0
        | SAT.Literal.neg _ => 1) ≤
        Finset.sum C (fun _l ↦ (1 : ℕ)) := by
    refine Finset.sum_le_sum ?_
    intro l hl
    cases l <;> simp
  calc
    Finset.sum C (fun l ↦ match l with
      | SAT.Literal.pos _ => 0
      | SAT.Literal.neg _ => 1) ≤
        Finset.sum C (fun _l ↦ (1 : ℕ)) := hsum
    _ = C.card := by
      simp

/-- The signed clause objective on an integer vector `x`. -/
def objective {n : ℕ} (C : Clause n) (x : Fin n → ℤ) : ℤ :=
  Finset.sum C fun l ↦
    match l with
    | .pos j => x j
    | .neg j => -x j

/-- The integer vector `x` falsifies `C` when every positive literal is `0` and every negative
literal is `1`. -/
def falsifiedBy {n : ℕ} (C : Clause n) (x : Fin n → ℤ) : Prop :=
  ∀ l ∈ C,
    match l with
    | .pos j => x j = 0
    | .neg j => x j = 1

/-- Expanding `C.falsifiedBy x` gives the literalwise falsity conditions. -/
theorem falsifiedBy_iff {n : ℕ} {C : Clause n} {x : Fin n → ℤ} :
    C.falsifiedBy x ↔
      ∀ l ∈ C,
        match l with
        | .pos j => x j = 0
        | .neg j => x j = 1 :=
  Iff.rfl

/-- the normalized slack contributed by a single literal under the
integer assignment `x`. -/
def literalSlack {n : ℕ} (x : Fin n → ℤ) (l : Literal n) : ℤ :=
  match l with
  | .pos j => x j
  | .neg j => 1 - x j

/-- adding `C.negativeCount` to the clause objective rewrites it as
the sum of the literalwise slack terms. -/
theorem objective_add_negativeCount_eq_sumLiteralSlack
    {n : ℕ} (C : Clause n) (x : Fin n → ℤ) :
    C.objective x + (C.negativeCount : ℤ) = Finset.sum C (literalSlack x) := by
  -- Rewrite both clause statistics as sums so the literal contributions can be combined.
  rw [objective, negativeCount, Nat.cast_sum, ← Finset.sum_add_distrib]
  -- Each literal then simplifies to its normalized slack contribution.
  refine Finset.sum_congr rfl ?_
  intro l hl
  cases l with
  | pos j =>
      simp [literalSlack]
  | neg j =>
      simp [literalSlack, sub_eq_add_neg, add_comm]

/-- every normalized literal slack is nonnegative for a binary
integer assignment. -/
theorem literalSlack_nonneg_of_binary
    {n : ℕ} {x : Fin n → ℤ} (hx : ∀ j, x j = 0 ∨ x j = 1) (l : Literal n) :
    0 ≤ literalSlack x l := by
  -- Binary coordinates force each slack to be either `0` or `1`.
  cases l with
  | pos j =>
      rcases hx j with h0 | h1
      · simp [literalSlack, h0]
      · simp [literalSlack, h1]
  | neg j =>
      rcases hx j with h0 | h1
      · simp [literalSlack, h0]
      · simp [literalSlack, h1]

/-- for a binary assignment, a normalized literal slack vanishes
exactly when that literal is falsified. -/
theorem literalSlack_eq_zero_iff_of_binary
    {n : ℕ} {x : Fin n → ℤ} (hx : ∀ j, x j = 0 ∨ x j = 1) (l : Literal n) :
    literalSlack x l = 0 ↔
      match l with
      | .pos j => x j = 0
      | .neg j => x j = 1 := by
  -- Binary coordinates reduce the slack computation to the two possible cases.
  cases l with
  | pos j =>
      rcases hx j with h0 | h1
      · simp [literalSlack, h0]
      · simp [literalSlack, h1]
  | neg j =>
      rcases hx j with h0 | h1
      · simp [literalSlack, h0]
      · simp [literalSlack, h1]

/-- For a binary integer vector, the clause objective attains `-(C.negativeCount : ℤ)` exactly
when `x` falsifies the clause `C`. -/
theorem objective_eq_neg_negativeCount_iff_falsifiedBy_of_binary
    {n : ℕ} (C : Clause n) {x : Fin n → ℤ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    C.objective x = -(C.negativeCount : ℤ) ↔ C.falsifiedBy x := by
  -- Move the target value to a zero-sum statement over normalized literal slacks.
  rw [eq_neg_iff_add_eq_zero, objective_add_negativeCount_eq_sumLiteralSlack]
  -- A sum of nonnegative slacks vanishes exactly when every literal slack vanishes.
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l _hl ↦ literalSlack_nonneg_of_binary hx l]
  -- The pointwise zero condition is exactly the clause falsity predicate.
  rw [falsifiedBy_iff]
  constructor
  · intro h l hl
    exact (literalSlack_eq_zero_iff_of_binary hx l).mp (h l hl)
  · intro h l hl
    exact (literalSlack_eq_zero_iff_of_binary hx l).mpr (h l hl)

end Clause

namespace Clause

/-- The satisfaction criterion for a clause assembled from positive and negative
occurrences indexed by finite sets. -/
theorem indexSets_satisfiedBy_iff
    {n : ℕ} (P N : Finset (Fin n)) (β : Fin n → Bool) :
    SAT.Clause.satisfiedBy (P.image SAT.Literal.pos ∪ N.image SAT.Literal.neg) β ↔
      (∃ j ∈ P, β j = true) ∨ ∃ j ∈ N, β j = false := by
  rw [satisfiedBy_iff_exists_mem]
  constructor
  · rintro ⟨l, hl, hsatisfied⟩
    rw [Finset.mem_union] at hl
    rcases hl with hpos | hneg
    · rw [Finset.mem_image] at hpos
      obtain ⟨j, hj, rfl⟩ := hpos
      exact Or.inl ⟨j, hj, (SAT.Literal.satisfiedBy_pos_iff β j).mp hsatisfied⟩
    · rw [Finset.mem_image] at hneg
      obtain ⟨j, hj, rfl⟩ := hneg
      exact Or.inr ⟨j, hj, (SAT.Literal.satisfiedBy_neg_iff β j).mp hsatisfied⟩
  · rintro (⟨j, hj, hβ⟩ | ⟨j, hj, hβ⟩)
    · exact ⟨SAT.Literal.pos j, by
        rw [Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨j, hj, rfl⟩,
        (SAT.Literal.satisfiedBy_pos_iff β j).mpr hβ⟩
    · exact ⟨SAT.Literal.neg j, by
        rw [Finset.mem_union]
        right
        rw [Finset.mem_image]
        exact ⟨j, hj, rfl⟩,
        (SAT.Literal.satisfiedBy_neg_iff β j).mpr hβ⟩

private lemma boolIndicators_nonneg (b : Bool) :
    (0 ≤ if b then (1 : ℝ) else 0) ∧ (0 ≤ if b then (0 : ℝ) else 1) := by
  cases b <;> simp

private lemma existsTrueOrFalse_iff_one_le_indicatorSums
    {α : Type*} (P N : Finset α) (β : α → Bool) :
    ((∃ j ∈ P, β j = true) ∨ ∃ j ∈ N, β j = false) ↔
      1 ≤ P.sum (fun j ↦ if β j then (1 : ℝ) else 0) +
        N.sum (fun j ↦ if β j then (0 : ℝ) else 1) := by
  constructor
  · rintro (⟨j, hj, hβ⟩ | ⟨j, hj, hβ⟩)
    · have hP : 1 ≤ P.sum (fun i ↦ if β i then (1 : ℝ) else 0) := by
        calc
          1 = (if β j then (1 : ℝ) else 0) := by simp [hβ]
          _ ≤ P.sum (fun i ↦ if β i then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun i ↦ if β i then (1 : ℝ) else 0)
              (fun i _ ↦ (boolIndicators_nonneg (β i)).1) hj
      have hN : 0 ≤ N.sum (fun i ↦ if β i then (0 : ℝ) else 1) :=
        Finset.sum_nonneg fun i _ ↦ (boolIndicators_nonneg (β i)).2
      calc
        1 = 1 + 0 := (add_zero 1).symm
        _ ≤ P.sum (fun i ↦ if β i then (1 : ℝ) else 0) +
            N.sum (fun i ↦ if β i then (0 : ℝ) else 1) := add_le_add hP hN
    · have hN : 1 ≤ N.sum (fun i ↦ if β i then (0 : ℝ) else 1) := by
        calc
          1 = (if β j then (0 : ℝ) else 1) := by simp [hβ]
          _ ≤ N.sum (fun i ↦ if β i then (0 : ℝ) else 1) :=
            Finset.single_le_sum (f := fun i ↦ if β i then (0 : ℝ) else 1)
              (fun i _ ↦ (boolIndicators_nonneg (β i)).2) hj
      have hP : 0 ≤ P.sum (fun i ↦ if β i then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ ↦ (boolIndicators_nonneg (β i)).1
      calc
        1 = 0 + 1 := (zero_add 1).symm
        _ ≤ P.sum (fun i ↦ if β i then (1 : ℝ) else 0) +
            N.sum (fun i ↦ if β i then (0 : ℝ) else 1) := add_le_add hP hN
  · intro hsum
    by_contra hnone
    have hPnone : ¬ ∃ j ∈ P, β j = true := fun h => hnone (Or.inl h)
    have hNnone : ¬ ∃ j ∈ N, β j = false := fun h => hnone (Or.inr h)
    have hPzero : P.sum (fun i ↦ if β i then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      cases hβ : β i with
      | false => simp
      | true => exact (hPnone ⟨i, hi, hβ⟩).elim
    have hNzero : N.sum (fun i ↦ if β i then (0 : ℝ) else 1) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      cases hβ : β i with
      | false => exact (hNnone ⟨i, hi, hβ⟩).elim
      | true => simp
    have himpossible : (1 : ℝ) ≤ 0 := by
      simpa [hPzero, hNzero] using hsum
    exact (not_le_of_gt zero_lt_one) himpossible

private lemma sumBoolIndicators_eq_card
    {α : Type*} (S : Finset α) (β : α → Bool) :
    S.sum (fun j ↦ if β j then (1 : ℝ) else 0) +
        S.sum (fun j ↦ if β j then (0 : ℝ) else 1) = (S.card : ℝ) := by
  rw [← Finset.sum_add_distrib]
  calc
    S.sum (fun j ↦ (if β j then (1 : ℝ) else 0) + (if β j then 0 else 1)) =
        S.sum (fun _j ↦ (1 : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      cases β j <;> simp
    _ = (S.card : ℝ) := by simp

/-- The Boolean clause criterion in terms of the associated real indicator
inequality for disjoint positive and negative index sets. -/
theorem fromIndexSets_satisfiedBy_iff_clauseInequality
    {n : ℕ} (P N : Finset (Fin n)) (hdisj : Disjoint P N) (β : Fin n → Bool) :
    SAT.Clause.satisfiedBy (P.image SAT.Literal.pos ∪ N.image SAT.Literal.neg) β ↔
      P.sum (fun j ↦ if β j then (1 : ℝ) else 0) -
          N.sum (fun j ↦ if β j then (1 : ℝ) else 0) ≥
        1 - (N.card : ℝ) := by
  rw [indexSets_satisfiedBy_iff, existsTrueOrFalse_iff_one_le_indicatorSums]
  rw [← sumBoolIndicators_eq_card N β]
  rw [add_comm (N.sum fun j ↦ if β j then (1 : ℝ) else 0)]
  rw [sub_add_eq_sub_sub]
  constructor
  · intro hsum
    exact sub_le_sub_right ((sub_le_iff_le_add).mpr hsum) _
  · intro hineq
    exact (sub_le_iff_le_add).mp ((sub_le_sub_iff_right _).mp hineq)

/-- A binary integer vector has clause objective at least the negation of the negative-literal count. -/
theorem objectiveGeNegNegativeCountOfBinary
    {n : ℕ} (C : Clause n) {x : Fin n → ℤ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    -(C.negativeCount : ℤ) ≤ C.objective x := by
  rw [neg_le_iff_add_nonneg, objective_add_negativeCount_eq_sumLiteralSlack]
  exact Finset.sum_nonneg fun l _hl ↦ literalSlack_nonneg_of_binary hx l

/-- For a binary integer vector, strict violation of the clause bound is equivalent to falsification. -/
theorem objectiveLtRhsIffFalsifiedByOfBinary
    {n : ℕ} (C : Clause n) {x : Fin n → ℤ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    C.objective x < 1 - (C.negativeCount : ℤ) ↔ C.falsifiedBy x := by
  constructor
  · intro hlt
    have hupper : C.objective x ≤ -(C.negativeCount : ℤ) := by
      rw [← Int.lt_add_one_iff]
      simpa [sub_eq_add_neg, add_comm] using hlt
    have heq : C.objective x = -(C.negativeCount : ℤ) :=
      le_antisymm hupper (objectiveGeNegNegativeCountOfBinary C hx)
    exact (C.objective_eq_neg_negativeCount_iff_falsifiedBy_of_binary hx).mp heq
  · intro hfalsified
    have heq : C.objective x = -(C.negativeCount : ℤ) :=
      (C.objective_eq_neg_negativeCount_iff_falsifiedBy_of_binary hx).mpr hfalsified
    rw [heq, sub_eq_add_neg, add_comm]
    exact Int.lt_add_one_iff.mpr (le_refl (-(C.negativeCount : ℤ)))

/-- A Boolean assignment fails to satisfy a clause exactly when its canonical 0/1 encoding strictly violates the clause bound. -/
theorem notSatisfiedByIffObjectiveLtRhsOfBoolVector
    {n : ℕ} (C : Clause n) (τ : Fin n → Bool) :
    ¬ C.satisfiedBy τ ↔
      C.objective (fun j ↦ if τ j then 1 else 0) < 1 - (C.negativeCount : ℤ) := by
  have hbinary : ∀ j, (if τ j then (1 : ℤ) else 0) = 0 ∨
      (if τ j then (1 : ℤ) else 0) = 1 := by
    intro j
    cases τ j <;> simp
  have hliteral (l : SAT.Literal n) :
      ¬ l.satisfiedBy τ ↔
        match l with
        | .pos j => (if τ j then (1 : ℤ) else 0) = 0
        | .neg j => (if τ j then (1 : ℤ) else 0) = 1 := by
    cases l with
    | pos j =>
        cases hτ : τ j <;> simp [SAT.Literal.satisfiedBy, hτ]
    | neg j =>
        cases hτ : τ j <;> simp [SAT.Literal.satisfiedBy, hτ]
  rw [objectiveLtRhsIffFalsifiedByOfBinary C hbinary,
    satisfiedBy_iff_exists_mem, falsifiedBy_iff]
  constructor
  · intro hnot l hl
    exact (hliteral l).mp fun hsatisfied ↦ hnot ⟨l, hl, hsatisfied⟩
  · intro hall hsatisfied
    obtain ⟨l, hl, hlSatisfied⟩ := hsatisfied
    exact (hliteral l).mpr (hall l hl) hlSatisfied

/-- A Boolean assignment satisfies a clause exactly when its 0/1 integer encoding gives a
clause objective at least one minus the negative-literal count. -/
theorem satisfiedBy_iff_rhs_le_objective
    {n : ℕ} (C : SAT.Clause n) (τ : Fin n → Bool) :
    C.satisfiedBy τ ↔
      1 - (C.negativeCount : ℤ) ≤
        C.objective (fun j ↦ if τ j then (1 : ℤ) else 0) := by
  constructor
  · intro hsatisfied
    -- Satisfaction excludes the complementary strict-violation condition.
    apply le_of_not_gt
    intro hlt
    exact ((C.notSatisfiedByIffObjectiveLtRhsOfBoolVector τ).mpr hlt) hsatisfied
  · intro hobjective
    -- The non-strict bound contradicts every strict violation of the clause inequality.
    by_contra hnotSatisfied
    have hlt := (C.notSatisfiedByIffObjectiveLtRhsOfBoolVector τ).mp hnotSatisfied
    exact (not_lt_of_ge hobjective) hlt

end Clause

namespace Instance

/-- A SAT instance has a satisfying assignment when some Boolean valuation satisfies every clause.
-/
def hasSatisfyingAssignment (I : SAT.Instance) : Prop :=
  ∃ τ : Fin I.n → Bool, ∀ i : Fin I.m, (I.clauses i).satisfiedBy τ

/-- Expanding `I.hasSatisfyingAssignment` yields the textbook existential over truth assignments
that satisfy all clauses of `I`. -/
theorem hasSatisfyingAssignment_iff (I : SAT.Instance) :
    I.hasSatisfyingAssignment ↔
      ∃ τ : Fin I.n → Bool, ∀ i : Fin I.m, (I.clauses i).satisfiedBy τ := by
  -- This is the definitional expansion of the SAT satisfiability predicate.
  rfl

/-- The encoding size of a SAT instance counts variables, clauses, and literal occurrences. -/
def encodingSize (I : SAT.Instance) : ℕ :=
  I.n + I.m + ∑ i : Fin I.m, (I.clauses i).card

/-- Expanding `I.encodingSize` yields the variable count, clause count, and total literal count.
-/
theorem encodingSize_eq (I : SAT.Instance) :
    I.encodingSize = I.n + I.m + ∑ i : Fin I.m, (I.clauses i).card := by
  -- The encoding size theorem just unfolds the stored formula.
  rfl

/-- The canonical decision problem attached to SAT uses `SAT.Instance` as instances, the encoding
size `SAT.Instance.encodingSize`, and the yes-instances consisting of satisfiable formulas. -/
noncomputable abbrev decisionProblem : DecisionProblem :=
  DecisionProblem.ofYesSet SAT.Instance.encodingSize { I | I.hasSatisfyingAssignment }

/-- The Boolean answer of `SAT.Instance.decisionProblem` is true exactly when the SAT instance has
a satisfying assignment. -/
theorem decisionProblem_answer_eq_true_iff (I : SAT.Instance) :
    SAT.Instance.decisionProblem.answer I = true ↔ I.hasSatisfyingAssignment := by
  simp [decisionProblem]

end Instance

end SAT
