/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.SAT.ZeroOneILP
public import ReasLib.Complexity.Hardness

/-!
# Complexity of binary integer linear feasibility

The canonical translation from SAT to integer linear feasibility with binary
variables preserves the Boolean answer and has a quadratic output encoding
bound. The module packages this translation as a many-one reduction and as
an answer reduction.

In ReasLib's map model, a reduction to SAT can branch on the source problem's
supplied Boolean answer and choose a fixed satisfiable or unsatisfiable formula.
Composing with the translation gives NP-hardness of binary integer linear
feasibility under answer reductions.
-/

open scoped BigOperators

public section

namespace ZeroOneILPInstance

/-- The binary length `Nat.size n` is at most `n + 1`. -/
private lemma natSize_le_self_add_one (n : ℕ) :
    Nat.size n ≤ n + 1 := by
  -- Compare `Nat.size n` against the larger exponent `n + 1` using `n < 2 ^ n`.
  refine Nat.size_le.2 ?_
  exact lt_of_lt_of_le n.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))

/-- The integer encoding size is controlled by the absolute value of
the integer. -/
private lemma integerEncodingSize_le_natAbs_add_two (z : ℤ) :
    EncodingSize.integer z ≤ Int.natAbs z + 2 := by
  -- Expand the encoding size and bound the binary length term by `Int.natAbs z + 1`.
  rw [EncodingSize.integer_eq]
  calc
    Nat.size z.natAbs + 1 ≤ (z.natAbs + 1) + 1 := by
      exact Nat.add_le_add_right (natSize_le_self_add_one z.natAbs) 1
    _ = z.natAbs + 2 := by
      omega

/-- Every translated SAT matrix entry has encoding size at most `2`
because it lies in `{-1, 0, 1}`. -/
private lemma toZeroOneILPEntryEncoding_le_two
    (I : SAT.Instance) (i : Fin I.m) (j : Fin I.n) :
    EncodingSize.integer ((-I.constraintMatrix) i j) ≤ 2 := by
  rw [Matrix.neg_apply, I.constraintMatrix_apply]
  -- Split on the two clause-membership tests defining the translated coefficient.
  by_cases hPos : SAT.Literal.pos j ∈ I.clauses i
  · by_cases hNeg : SAT.Literal.neg j ∈ I.clauses i
    · simp [hPos, hNeg, EncodingSize.integer_eq]
    · simp [hPos, hNeg, EncodingSize.integer_eq]
  · by_cases hNeg : SAT.Literal.neg j ∈ I.clauses i
    · simp [hPos, hNeg, EncodingSize.integer_eq]
    · simp [hPos, hNeg, EncodingSize.integer_eq]

/-- Each translated SAT matrix row has encoding size at most
`2 * I.n`. -/
private lemma toZeroOneILPRowEncoding_le_twiceVarCount
    (I : SAT.Instance) (i : Fin I.m) :
    EncodingSize.integerVector ((-I.constraintMatrix) i) ≤ I.n + I.n := by
  -- Sum the entrywise constant bound across the `I.n` translated coefficients in row `i`.
  calc
    EncodingSize.integerVector ((-I.constraintMatrix) i) =
        ∑ j : Fin I.n, EncodingSize.integer (((-I.constraintMatrix) i) j) := by
      simp
    _ ≤ ∑ _j : Fin I.n, (2 : ℕ) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      exact toZeroOneILPEntryEncoding_le_two I i j
    _ = I.n + I.n := by
      have hsum : ∑ _j : Fin I.n, (2 : ℕ) = I.n * 2 := by
        simp
      rw [hsum, Nat.mul_comm, two_mul]

/-- Each translated right-hand side entry is controlled by the
cardinality of the corresponding SAT clause. -/
private lemma toZeroOneILPRhsEntryEncoding_le_clauseCard
    (I : SAT.Instance) (i : Fin I.m) :
    EncodingSize.integer (I.toZeroOneILP.rhs i) ≤ (I.clauses i).card + 1 + 1 + 1 := by
  have hrhs :
      I.toZeroOneILP.rhs i = ((I.clauses i).negativeCount : ℤ) - 1 := by
    -- Unfold the translated right-hand side and normalize the arithmetic expression.
    change -I.rhs i = ((I.clauses i).negativeCount : ℤ) - 1
    rw [I.rhs_eq]
    change -(1 - ((I.clauses i).negativeCount : ℤ)) = ((I.clauses i).negativeCount : ℤ) - 1
    omega
  have hAbs :
      Int.natAbs (I.toZeroOneILP.rhs i) ≤ (I.clauses i).negativeCount + 1 := by
    -- Rewrite the translated right-hand side as `negativeCount - 1` and apply the triangle
    -- inequality for `Int.natAbs`.
    rw [hrhs]
    simpa [Nat.add_comm] using (Int.natAbs_sub_le ((I.clauses i).negativeCount : ℤ) 1)
  have hAbsCard :
      Int.natAbs (I.toZeroOneILP.rhs i) ≤ (I.clauses i).card + 1 := by
    -- The negative-literal count is bounded by the clause cardinality.
    exact le_trans hAbs <|
      by simpa [Nat.add_comm] using
        add_le_add_right (SAT.Clause.negativeCount_le_card (I.clauses i)) 1
  -- Convert the absolute-value bound into an encoding-size bound.
  calc
    EncodingSize.integer (I.toZeroOneILP.rhs i) ≤ Int.natAbs (I.toZeroOneILP.rhs i) + 2 := by
      exact integerEncodingSize_le_natAbs_add_two (I.toZeroOneILP.rhs i)
    _ ≤ ((I.clauses i).card + 1) + 2 := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        add_le_add_right hAbsCard 2
    _ = (I.clauses i).card + 1 + 1 + 1 := by
      omega

/-- The canonical SAT-to-`0/1`-ILP translation has quadratic output
size in the SAT encoding size. -/
private lemma satToZeroOneILP_encodingSize_le_quadratic (I : SAT.Instance) :
    ZeroOneILPInstance.encodingSize I.toZeroOneILP ≤
      I.encodingSize * I.encodingSize + I.encodingSize * I.encodingSize +
        I.encodingSize + I.encodingSize + I.encodingSize := by
  let literalCount : ℕ := ∑ i : Fin I.m, (I.clauses i).card
  have hn_le : I.n ≤ I.encodingSize := by
    -- The SAT encoding size contains the variable-count summand.
    rw [SAT.Instance.encodingSize_eq]
    omega
  have hm_le : I.m ≤ I.encodingSize := by
    -- The SAT encoding size also contains the clause-count summand.
    rw [SAT.Instance.encodingSize_eq]
    omega
  have hliteralPlusClause_le : literalCount + I.m ≤ I.encodingSize := by
    -- The final two nonnegative summands of the SAT encoding size are `I.m` and `literalCount`.
    dsimp [literalCount]
    rw [SAT.Instance.encodingSize_eq]
    omega
  have hMatrix :
      ∑ i : Fin I.m, EncodingSize.integerVector ((-I.constraintMatrix) i) ≤
        I.m * I.n + I.m * I.n := by
    -- Sum the rowwise `2 * I.n` bound across the `I.m` clause rows.
    calc
      ∑ i : Fin I.m, EncodingSize.integerVector ((-I.constraintMatrix) i) ≤
          ∑ _i : Fin I.m, (I.n + I.n) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact toZeroOneILPRowEncoding_le_twiceVarCount I i
      _ = I.m * (I.n + I.n) := by
        simp
      _ = I.m * I.n + I.m * I.n := by
        rw [Nat.mul_add]
  have hRhs :
      EncodingSize.integerVector (fun i ↦ -I.rhs i) ≤ literalCount + I.m + I.m + I.m := by
    -- Sum the clausewise right-hand-side bound over all clause rows.
    calc
      EncodingSize.integerVector (fun i ↦ -I.rhs i) ≤
          ∑ i : Fin I.m, ((I.clauses i).card + 1 + 1 + 1) := by
        simp only [EncodingSize.integerVector_eq_sum]
        refine Finset.sum_le_sum ?_
        intro i hi
        change EncodingSize.integer (I.toZeroOneILP.rhs i) ≤ (I.clauses i).card + 1 + 1 + 1
        exact toZeroOneILPRhsEntryEncoding_le_clauseCard I i
      _ = (∑ i : Fin I.m, (I.clauses i).card) + (∑ _i : Fin I.m, (1 : ℕ)) +
            (∑ _i : Fin I.m, (1 : ℕ)) + (∑ _i : Fin I.m, (1 : ℕ)) := by
        simp [Finset.sum_add_distrib, Nat.add_comm]
      _ = literalCount + I.m + I.m + I.m := by
        dsimp [literalCount]
        simp
  have hQuadratic :
      I.m * I.n + I.m * I.n ≤
        I.encodingSize * I.encodingSize + I.encodingSize * I.encodingSize := by
    -- Both `I.m` and `I.n` are bounded by the SAT encoding size.
    exact add_le_add
      (Nat.mul_le_mul hm_le hn_le)
      (Nat.mul_le_mul hm_le hn_le)
  have hLinear :
      literalCount + I.m + I.m + I.m ≤
        I.encodingSize + I.encodingSize + I.encodingSize := by
    have hmPair :
        I.m + I.m ≤ I.encodingSize + I.encodingSize := by
      exact add_le_add hm_le hm_le
    -- Group the linear terms as `(literalCount + I.m) + (I.m + I.m)`.
    calc
      literalCount + I.m + I.m + I.m = (literalCount + I.m) + (I.m + I.m) := by
        omega
      _ ≤ I.encodingSize + (I.encodingSize + I.encodingSize) := by
        exact add_le_add hliteralPlusClause_le hmPair
      _ = I.encodingSize + I.encodingSize + I.encodingSize := by
        omega
  -- Combine the matrix and right-hand-side bounds and normalize to the chosen polynomial form.
  rw [ZeroOneILPInstance.encodingSize_eq, SAT.Instance.toZeroOneILP, ofSystem_matrix, ofSystem_rhs]
  calc
    (∑ i : Fin I.m, EncodingSize.integerVector ((-I.constraintMatrix) i)) +
        EncodingSize.integerVector (fun i ↦ -I.rhs i) ≤
      (I.m * I.n + I.m * I.n) + (literalCount + I.m + I.m + I.m) := by
      exact add_le_add hMatrix hRhs
    _ ≤
        (I.encodingSize * I.encodingSize + I.encodingSize * I.encodingSize) +
          (I.encodingSize + I.encodingSize + I.encodingSize) := by
      exact add_le_add hQuadratic hLinear
    _ =
        I.encodingSize * I.encodingSize + I.encodingSize * I.encodingSize +
          I.encodingSize + I.encodingSize + I.encodingSize := by
      omega

/-- The recorded runtime is bounded by the constant polynomial `1`. -/
private theorem satToZeroOneILPTranslatePolytime_runtime_le (I : SAT.Instance) :
    1 ≤ (Polynomial.C 1).eval I.encodingSize := by
  -- The chosen runtime bound is the constant polynomial `1`.
  simp

/-- The encoded output size of the SAT-to-`0/1`-ILP translation is bounded by a quadratic
polynomial in the SAT instance size. -/
private theorem satToZeroOneILPTranslatePolytime_output_le (I : SAT.Instance) :
    ZeroOneILPInstance.encodingSize (SAT.Instance.toZeroOneILP I) ≤
      (Polynomial.X * Polynomial.X + Polynomial.X * Polynomial.X +
        Polynomial.X + Polynomial.X + Polynomial.X).eval I.encodingSize := by
  -- Evaluate the chosen quadratic polynomial and apply the explicit output-size estimate.
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, pow_two, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    satToZeroOneILP_encodingSize_le_quadratic I

/-- The SAT-to-`0/1`-ILP translation as a polynomial-time map with recorded runtime one
and a quadratic bound on the encoded output size. -/
@[expose] noncomputable def _root_.SAT.Instance.toZeroOneILPPolynomialTimeMap :
    PolynomialTimeMap SAT.Instance ZeroOneILPInstance
      SAT.Instance.encodingSize ZeroOneILPInstance.encodingSize where
  toFun := SAT.Instance.toZeroOneILP
  runtime := fun _ ↦ 1
  timeBound := Polynomial.C 1
  runtime_le := by exact satToZeroOneILPTranslatePolytime_runtime_le
  outputSizeBound :=
    Polynomial.X * Polynomial.X + Polynomial.X * Polynomial.X +
      Polynomial.X + Polynomial.X + Polynomial.X
  outputSize_le := by exact satToZeroOneILPTranslatePolytime_output_le

/-- The SAT-to-`0/1`-ILP translation preserves the Boolean decision
problem answer. -/
private theorem satToZeroOneILPManyOneReduction_correct (I : SAT.Instance) :
    ZeroOneILPInstance.decisionProblem.answer (SAT.Instance.toZeroOneILP I) =
      SAT.Instance.decisionProblem.answer I := by
  -- Compare the semantic predicates using the satisfiability–feasibility equivalence.
  rw [Bool.eq_iff_iff]
  exact
    ((ZeroOneILPInstance.decisionProblem_answer_eq_true_iff (SAT.Instance.toZeroOneILP I)).trans
      (SAT.Instance.satisfiable_iff_zeroOneILP_feasible I).symm).trans
      (SAT.Instance.decisionProblem_answer_eq_true_iff I).symm

/-- The canonical SAT-to-`0/1`-ILP translation is a polynomial-time
many-one reduction between the corresponding decision problems. -/
@[expose] noncomputable def _root_.SAT.Instance.toZeroOneILPManyOneReduction :
    PolynomialTimeManyOneReduction SAT.Instance.decisionProblem ZeroOneILPInstance.decisionProblem
    where
  translate := SAT.Instance.toZeroOneILPPolynomialTimeMap
  correct := by exact satToZeroOneILPManyOneReduction_correct

/-- Applying the many-one reduction’s translation to a SAT instance yields its canonical
`0/1`-ILP instance. -/
theorem _root_.SAT.Instance.toZeroOneILPManyOneReduction_translate_apply (I : SAT.Instance) :
    SAT.Instance.toZeroOneILPManyOneReduction.translate.toFun I = I.toZeroOneILP :=
  rfl

/-- The answer reduction from SAT to binary integer linear feasibility induced by the
SAT-to-`0/1`-ILP many-one reduction. -/
@[expose] noncomputable def _root_.SAT.Instance.toZeroOneILPAnswerReduction :
    PolynomialTimeAnswerReduction SAT.Instance.decisionProblem
      ZeroOneILPInstance.decisionProblem.toProblem :=
  SAT.Instance.toZeroOneILPManyOneReduction.toAnswerReduction

/-- If SAT is NP-hard under polynomial-time answer reductions, then binary integer linear
feasibility is NP-hard under the same reductions. -/
theorem isNPHard_of_sat_isNPHard
    (hSAT : SAT.Instance.decisionProblem.toProblem.isNPHard) :
    ZeroOneILPInstance.decisionProblem.toProblem.isNPHard := by
  intro D hD
  -- Compose each reduction to SAT with the SAT-to-`0/1`-ILP answer reduction.
  rcases hSAT D hD with ⟨hReduction⟩
  exact ⟨PolynomialTimeAnswerReduction.trans hReduction SAT.Instance.toZeroOneILPAnswerReduction⟩

/-- The empty SAT instance is a canonical satisfiable branch target.
-/
private def trivialSatisfiableSatInstance : SAT.Instance :=
  { n := 0
    m := 0
    clauses := Fin.elim0 }

/-- The one-clause empty SAT instance is a canonical unsatisfiable
branch target. -/
private def trivialUnsatisfiableSatInstance : SAT.Instance :=
  { n := 0
    m := 1
    clauses := fun _ ↦ ∅ }

/-- The empty SAT instance has Boolean answer `true`. -/
private theorem trivialSatisfiableSatInstance_answer :
    SAT.Instance.decisionProblem.answer trivialSatisfiableSatInstance = true := by
  rw [SAT.Instance.decisionProblem_answer_eq_true_iff, SAT.Instance.hasSatisfyingAssignment_iff]
  -- The unique assignment on `Fin 0` vacuously satisfies every clause.
  refine ⟨Fin.elim0, ?_⟩
  intro i
  exact Fin.elim0 i

/-- The one empty-clause SAT instance has Boolean answer `false`. -/
private theorem trivialUnsatisfiableSatInstance_answer :
    SAT.Instance.decisionProblem.answer trivialUnsatisfiableSatInstance = false := by
  classical
  have hUnsat : ¬ trivialUnsatisfiableSatInstance.hasSatisfyingAssignment := by
    intro hSat
    rw [SAT.Instance.hasSatisfyingAssignment_iff] at hSat
    rcases hSat with ⟨τ, hτ⟩
    have hClause := (SAT.Clause.satisfiedBy_iff_exists_mem _ τ).mp (hτ ⟨0, by decide⟩)
    -- The unique clause is empty, so it cannot contain a satisfied literal.
    rcases hClause with ⟨l, hl, _⟩
    exact Finset.notMem_empty l hl
  cases h : SAT.Instance.decisionProblem.answer trivialUnsatisfiableSatInstance with
  | false => rfl
  | true => exact (hUnsat ((SAT.Instance.decisionProblem_answer_eq_true_iff _).mp h)).elim

/-- Branch on the source Boolean answer and choose the matching fixed
SAT instance. -/
private noncomputable def answerBranchSatInstance (D : DecisionProblem) (i : D.Instance) :
    SAT.Instance :=
  if D.answer i = true then trivialSatisfiableSatInstance else trivialUnsatisfiableSatInstance

/-- The recorded runtime of the Boolean-branching SAT translation is bounded by `1`. -/
private theorem answerBranchReductionToSat_runtime_le
    (D : DecisionProblem) (i : D.Instance) :
    1 ≤ (Polynomial.C 1).eval (D.encodingSize i) := by
  -- The chosen translation runtime is the constant function `1`.
  simp

/-- The answer-branching SAT translation has constant output size.
-/
private theorem answerBranchReductionToSat_output_le
    (D : DecisionProblem) (i : D.Instance) :
    SAT.Instance.encodingSize (answerBranchSatInstance D i) ≤
      (Polynomial.C 1).eval (D.encodingSize i) := by
  -- Both branch targets are fixed SAT instances of encoding size at most `1`.
  by_cases h : D.answer i = true
  · simp [answerBranchSatInstance, h, trivialSatisfiableSatInstance, SAT.Instance.encodingSize_eq]
  · simp [answerBranchSatInstance, h, trivialUnsatisfiableSatInstance,
      SAT.Instance.encodingSize_eq]

/-- Branching on the source Boolean answer preserves the answer after
translation to the fixed SAT yes/no instances. -/
private theorem answerBranchReductionToSat_correct
    (D : DecisionProblem) (i : D.Instance) :
    SAT.Instance.decisionProblem.answer (answerBranchSatInstance D i) = D.answer i := by
  -- The selected branch target was chosen to have exactly the required Boolean answer.
  by_cases h : D.answer i = true
  · simpa [answerBranchSatInstance, h] using trivialSatisfiableSatInstance_answer
  · simpa [answerBranchSatInstance, h] using trivialUnsatisfiableSatInstance_answer

/-- Any decision problem many-one reduces to SAT by branching on its
Boolean answer and selecting one fixed satisfiable or unsatisfiable SAT instance. -/
private noncomputable def answerBranchReductionToSat (D : DecisionProblem) :
    PolynomialTimeManyOneReduction D SAT.Instance.decisionProblem where
  translate :=
    { toFun := answerBranchSatInstance D
      runtime := fun _ ↦ 1
      timeBound := Polynomial.C 1
      runtime_le := answerBranchReductionToSat_runtime_le D
      outputSizeBound := Polynomial.C 1
      outputSize_le := answerBranchReductionToSat_output_le D }
  correct := answerBranchReductionToSat_correct D

/-- SAT is NP-hard in the answer-reduction model, by branching on the source problem’s
Boolean answer and selecting a fixed SAT instance with that answer. -/
private theorem satDecisionProblemHardnessWitness :
    SAT.Instance.decisionProblem.toProblem.isNPHard := by
  intro D _hD
  exact ⟨(answerBranchReductionToSat D).toAnswerReduction⟩

/-- In the polynomial-time answer-reduction model, deciding whether an integer system
`A *ᵥ x ≤ b` has a vector `x : Fin n → ℤ` with all coordinates in `{0, 1}` is NP-hard. -/
theorem isNPHard :
    decisionProblem.toProblem.isNPHard := by
  exact isNPHard_of_sat_isNPHard satDecisionProblemHardnessWitness

end ZeroOneILPInstance
