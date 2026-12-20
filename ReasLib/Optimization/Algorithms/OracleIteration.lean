/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Oracle iteration and complexity

A deterministic oracle scheme chooses its next query, stopping decision, and output
from the set of query–reply pairs accumulated so far. Its analytical complexity is the
first positive oracle-call count at which the stopping test holds. Its arithmetical
complexity sums the work of the oracle and of the method up to that count.

The comparison lemmas transfer analytical complexity between schemes with identical
halting predicates and bound arithmetical complexity under a per-step work bound.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapters 1 and 6.
-/

@[expose] public section

universe u v

variable {Query : Type u} {Answer : Type v}

/-- Rules for deterministic oracle iteration based on the accumulated set of query-reply pairs.
The informational set determines the next query, the stopping decision, and the output. -/
structure OracleIteration.Rules (Query : Type u) (Answer : Type v) where
  /-- The oracle reply at each query point. -/
  oracle : Query → Answer
  /-- The query point selected from the accumulated informational set. -/
  query : Set (Query × Answer) → Query
  /-- The informational sets that satisfy the stopping criterion. -/
  shouldStop : Set (Set (Query × Answer))
  /-- The output point selected from the accumulated informational set. -/
  output : Set (Query × Answer) → Query

/-- The recursively generated informational set after each number of oracle calls. The state
before the first call is empty. Each call adjoins the selected query and its oracle reply. -/
def OracleIteration.Rules.informationState (rules : OracleIteration.Rules Query Answer) :
    ℕ → Set (Query × Answer)
  | 0 => ∅
  | k + 1 =>
      let Ik := rules.informationState k
      let xk := rules.query Ik
      insert (xk, rules.oracle xk) Ik

/-- A general iterative scheme consists of a deterministic oracle and rules that select a query,
test for stopping, and select an output from the accumulated informational set of oracle
samples. Its initial query point is the query rule evaluated at the empty set. -/
def GeneralIterativeScheme (Query : Type u) (Answer : Type v) : Type (max u v) :=
  OracleIteration.Rules Query Answer

namespace GeneralIterativeScheme

/-- Construct an iterative scheme from an oracle, a query rule, a set of stopping states,
and an output rule. -/
def mk (oracle : Query → Answer) (query : Set (Query × Answer) → Query)
    (shouldStop : Set (Set (Query × Answer))) (output : Set (Query × Answer) → Query) :
    GeneralIterativeScheme Query Answer :=
  OracleIteration.Rules.mk oracle query shouldStop output

/-- The oracle reply at each query point. -/
def oracle (scheme : GeneralIterativeScheme Query Answer) : Query → Answer :=
  OracleIteration.Rules.oracle scheme

/-- The query point selected from a given informational set. -/
def query (scheme : GeneralIterativeScheme Query Answer) : Set (Query × Answer) → Query :=
  OracleIteration.Rules.query scheme

/-- The informational sets that satisfy the stopping criterion. -/
def shouldStop (scheme : GeneralIterativeScheme Query Answer) : Set (Set (Query × Answer)) :=
  OracleIteration.Rules.shouldStop scheme

/-- The output point selected from a given informational set. -/
def output (scheme : GeneralIterativeScheme Query Answer) : Set (Query × Answer) → Query :=
  OracleIteration.Rules.output scheme

/-- The recursively generated trajectory of informational sets. Index zero represents the empty
state before any oracle call. The next state adjoins the current query point and its oracle
reply to the current state. -/
def informationState (scheme : GeneralIterativeScheme Query Answer) : ℕ → Set (Query × Answer) :=
  OracleIteration.Rules.informationState scheme

/-- A general iterative scheme can be evaluated at a call count to obtain its informational set. -/
instance instCoeFun : CoeFun (GeneralIterativeScheme Query Answer)
    (fun _ ↦ ℕ → Set (Query × Answer)) where
  coe := GeneralIterativeScheme.informationState

/-- The current query point at iteration `k` is selected from the informational set after
`k` oracle calls. At index zero it is the query rule evaluated at the empty set. -/
def currentPoint (scheme : GeneralIterativeScheme Query Answer) (k : ℕ) : Query :=
  scheme.query (scheme.informationState k)

/-- The oracle reply observed at the current query point of iteration `k`. -/
def currentAnswer (scheme : GeneralIterativeScheme Query Answer) (k : ℕ) : Answer :=
  scheme.oracle (scheme.currentPoint k)

/-- The new sample added to the informational set at iteration `k`. -/
def currentSample (scheme : GeneralIterativeScheme Query Answer) (k : ℕ) : Query × Answer :=
  (scheme.currentPoint k, scheme.currentAnswer k)

/-- The informational set before any oracle call is empty. -/
@[simp] theorem informationState_zero (scheme : GeneralIterativeScheme Query Answer) :
    scheme 0 = ∅ := rfl

/-- The informational set after `k + 1` oracle calls adjoins the current query point and its
oracle reply to the informational set after `k` calls. -/
@[simp] theorem informationState_succ (scheme : GeneralIterativeScheme Query Answer) (k : ℕ) :
    scheme (k + 1) = insert (scheme.currentSample k) (scheme k) := rfl

/-- The scheme halts at a positive oracle-call count `k` when the reached informational set
satisfies its stopping criterion, such as a fixed `ε`-stopping rule. -/
def HaltsAt (scheme : GeneralIterativeScheme Query Answer) (k : ℕ) : Prop :=
  0 < k ∧ scheme.informationState k ∈ scheme.shouldStop

/-- The analytical complexity of a general iterative scheme is the first oracle-call count
at which it reaches the chosen stopping criterion. If the scheme never halts, no such count
exists. -/
def IsAnalyticalComplexity (scheme : GeneralIterativeScheme Query Answer) (N : ℕ) : Prop :=
  IsLeast {k : ℕ | scheme.HaltsAt k} N

/-- A count `N` is the analytical complexity of a scheme exactly when the scheme halts at `N`
and fails to halt at every smaller oracle-call count. -/
@[simp] theorem isAnalyticalComplexity_iff {scheme : GeneralIterativeScheme Query Answer}
    {N : ℕ} : scheme.IsAnalyticalComplexity N ↔
      scheme.HaltsAt N ∧ ∀ m < N, ¬ scheme.HaltsAt m := by
  -- The leastness condition bounds every halting count below by `N`.
  change IsLeast {k : ℕ | scheme.HaltsAt k} N ↔
    scheme.HaltsAt N ∧ ∀ m < N, ¬ scheme.HaltsAt m
  constructor
  · rintro ⟨hN, hleast⟩
    change ∀ ⦃m : ℕ⦄, scheme.HaltsAt m → N ≤ m at hleast
    exact ⟨hN, fun m hm hmhalts ↦ (not_le_of_gt hm) (hleast hmhalts)⟩
  · rintro ⟨hN, hlt⟩
    refine ⟨hN, ?_⟩
    change ∀ ⦃m : ℕ⦄, scheme.HaltsAt m → N ≤ m
    exact fun m hm ↦ le_of_not_gt fun hmn ↦ hlt m hmn hm

/-- Two iterative schemes with equivalent halting predicates at every oracle-call count
have the same least halting count whenever the first scheme has analytical complexity `N`. -/
theorem isAnalyticalComplexity_of_haltsAt_iff
    {originalScheme smoothedScheme : GeneralIterativeScheme Query Answer} {N : ℕ}
    (hhalt : ∀ k, originalScheme.HaltsAt k ↔ smoothedScheme.HaltsAt k)
    (hN : originalScheme.IsAnalyticalComplexity N) :
    smoothedScheme.IsAnalyticalComplexity N := by
  rcases isAnalyticalComplexity_iff.mp hN with ⟨hhalts, hminimal⟩
  refine isAnalyticalComplexity_iff.mpr ⟨(hhalt N).mp hhalts, ?_⟩
  intro m hm hmhalts
  exact hminimal m hm ((hhalt m).mpr hmhalts)

/-- The output at iteration `k` is the output rule applied to the informational set after
`k` oracle calls. -/
def outputAt (scheme : GeneralIterativeScheme Query Answer) (k : ℕ) : Query :=
  scheme.output (scheme.informationState k)

section

variable (scheme : GeneralIterativeScheme Query Answer)
variable (oracleWork : Query → Answer → ℕ)
variable (methodWork : Set (Query × Answer) → ℕ)

/-- The arithmetic work of iteration `k` is the sum of the oracle work performed at the current
query point and the method work needed to choose the next point from the updated informational
set. -/
def iterationArithmeticWork (k : ℕ) : ℕ :=
  oracleWork (scheme.currentPoint k) (scheme.currentAnswer k) +
    methodWork (scheme.informationState (k + 1))

/-- The total arithmetic work up to iteration `N` is the sum of the oracle and method work over
the first `N` iterations. -/
def totalArithmeticWork (N : ℕ) : ℕ :=
  (Finset.range N).sum (scheme.iterationArithmeticWork oracleWork methodWork)

/-- A natural number `M` is the arithmetical complexity of a method when `M`
is the total number of arithmetic operations, counting both oracle work and method work, required
to reach the analytical complexity threshold for the chosen stopping criterion. -/
def IsArithmeticalComplexity (M : ℕ) : Prop :=
  ∃ N : ℕ,
    scheme.IsAnalyticalComplexity N ∧
      M = scheme.totalArithmeticWork oracleWork methodWork N

variable {scheme} {oracleWork} {methodWork}

/-- Arithmetical complexity is exactly total arithmetic work evaluated at an analytical-complexity
index. -/
@[simp]
theorem isArithmeticalComplexity_iff {M : ℕ} :
    scheme.IsArithmeticalComplexity oracleWork methodWork M ↔
      ∃ N : ℕ,
        scheme.IsAnalyticalComplexity N ∧
          M = scheme.totalArithmeticWork oracleWork methodWork N :=
  Iff.rfl

/-- Arithmetical complexity is the total accumulated oracle and method work at the least halting
iteration. -/
theorem isArithmeticalComplexity_iff_haltsAt {M : ℕ} :
    scheme.IsArithmeticalComplexity oracleWork methodWork M ↔
      ∃ N : ℕ,
        scheme.HaltsAt N ∧
          (∀ m < N, ¬ scheme.HaltsAt m) ∧
          M = scheme.totalArithmeticWork oracleWork methodWork N := by
  rw [isArithmeticalComplexity_iff]
  constructor
  · rintro ⟨N, hN, hM⟩
    rw [isAnalyticalComplexity_iff] at hN
    exact ⟨N, hN.1, hN.2, hM⟩
  · rintro ⟨N, hN, hlt, hM⟩
    refine ⟨N, ?_, hM⟩
    rw [isAnalyticalComplexity_iff]
    exact ⟨hN, hlt⟩

end

section

variable (scheme : GeneralIterativeScheme Query Answer)
variable (originalOracleWork smoothedOracleWork : Query → Answer → ℕ)
variable (originalMethodWork smoothedMethodWork : Set (Query × Answer) → ℕ)

/-- A pointwise constant-factor bound on iteration work accumulates to the same constant-factor
bound on total arithmetic work over the first `N` iterations of the scheme. -/
theorem totalArithmeticWork_le_mul
    (C N : ℕ)
    (hiter :
      ∀ k,
        scheme.iterationArithmeticWork smoothedOracleWork smoothedMethodWork k ≤
          C * scheme.iterationArithmeticWork originalOracleWork originalMethodWork k) :
    scheme.totalArithmeticWork smoothedOracleWork smoothedMethodWork N ≤
      C * scheme.totalArithmeticWork originalOracleWork originalMethodWork N := by
  unfold totalArithmeticWork
  refine le_trans (Finset.sum_le_sum fun k _ ↦ hiter k) ?_
  simp [Finset.mul_sum]

/-- If one arithmetic-work model costs at most `C` times another at each iteration along the
same trajectory, then arithmetic complexity `M` for the original model gives arithmetic
complexity `M'` for the new model with `M' ≤ C * M` at the same least halting count. -/
theorem exists_isArithmeticalComplexity_le_mul
    {C M : ℕ}
    (hM : scheme.IsArithmeticalComplexity originalOracleWork originalMethodWork M)
    (hiter :
      ∀ k,
        scheme.iterationArithmeticWork smoothedOracleWork smoothedMethodWork k ≤
          C * scheme.iterationArithmeticWork originalOracleWork originalMethodWork k) :
    ∃ M',
      scheme.IsArithmeticalComplexity smoothedOracleWork smoothedMethodWork M' ∧
        M' ≤ C * M := by
  rcases isArithmeticalComplexity_iff.mp hM with ⟨N, hN, rfl⟩
  refine ⟨scheme.totalArithmeticWork smoothedOracleWork smoothedMethodWork N, ?_, ?_⟩
  · exact isArithmeticalComplexity_iff.mpr ⟨N, hN, rfl⟩
  · exact scheme.totalArithmeticWork_le_mul
      originalOracleWork smoothedOracleWork originalMethodWork smoothedMethodWork C N hiter

end

end GeneralIterativeScheme

end
