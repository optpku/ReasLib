/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.QuadraticIntegerFeasibility
import Mathlib.Data.List.GetD

/-!
# Straight-line compilation to quadratic integer constraints

Constant, copy, addition, multiplication, and nonnegativity gates impose
relations on named integer slots. Each gate compiles to inequalities of
degree at most two, with equations encoded by pairs of opposite inequalities.
For a nonempty block with all slot references in range, the compiled instance
is feasible exactly when an integer assignment of the declared length satisfies
every gate.
-/

@[expose] public section

namespace QuadraticIntegerFeasibility

/-- Straight-line gates impose constant, copy, addition, multiplication, or
nonnegativity conditions on integer slots. -/
inductive StraightLineGate where
  | const (slot : ℕ) (value : ℤ)
  | copy (slot source : ℕ)
  | add (slot lhs rhs : ℕ)
  | mul (slot lhs rhs : ℕ)
  | nonneg (slot : ℕ)

namespace StraightLineGate

/-- The semantic meaning of one straight-line arithmetic gate. -/
def holds (assignment : List ℤ) : StraightLineGate → Prop
  | const slot value => assignment.getD slot 0 = value
  | copy slot source => assignment.getD slot 0 = assignment.getD source 0
  | add slot lhs rhs =>
      assignment.getD slot 0 = assignment.getD lhs 0 + assignment.getD rhs 0
  | mul slot lhs rhs =>
      assignment.getD slot 0 = assignment.getD lhs 0 * assignment.getD rhs 0
  | nonneg slot => 0 ≤ assignment.getD slot 0

/-- The constraint polynomial for a gate encodes arithmetic equations by vanishing and
nonnegativity tests by being nonpositive. -/
def baseConstraint : StraightLineGate → Constraint
  | const slot value =>
      Constraint.ofData (-value) [LinearTerm.ofData slot 1] []
  | copy slot source =>
      Constraint.ofData 0 [LinearTerm.ofData slot 1, LinearTerm.ofData source (-1)] []
  | add slot lhs rhs =>
      Constraint.ofData 0
        [LinearTerm.ofData slot 1, LinearTerm.ofData lhs (-1), LinearTerm.ofData rhs (-1)] []
  | mul slot lhs rhs =>
      Constraint.ofData 0 [LinearTerm.ofData slot 1] [QuadraticTerm.ofData lhs rhs (-1)]
  | nonneg slot =>
      Constraint.ofData 0 [LinearTerm.ofData slot (-1)] []

/-- Compilation of one straight-line gate to coded quadratic
inequalities. -/
def compile (gate : StraightLineGate) : List Constraint :=
  match gate with
  | nonneg _ => [gate.baseConstraint]
  | _ => gate.baseConstraint.asEquation

/-- Every compiled gate contributes at least one coded inequality, so a
nonempty straight-line program will later yield a nonempty feasibility instance. -/
lemma compile_ne_nil (gate : StraightLineGate) :
    gate.compile ≠ [] := by
  cases gate <;> simp [compile, Constraint.asEquation]

/-- The base constraint of a constant gate evaluates to the expected slot
minus the required constant. -/
private lemma eval_baseConstraint_const (slot : ℕ) (value : ℤ) (assignment : List ℤ) :
    evalConstraint (baseConstraint (.const slot value)) assignment =
      assignment.getD slot 0 - value := by
  -- Expand the single linear monomial and normalize the resulting arithmetic expression.
  rw [baseConstraint, evalConstraint_eq]
  simpa [Constraint.ofData, LinearTerm.ofData, evalLinearTerms, evalQuadraticTerms, sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm]

/-- The base constraint of a copy gate evaluates to the target slot minus
the source slot. -/
private lemma eval_baseConstraint_copy (slot source : ℕ) (assignment : List ℤ) :
    evalConstraint (baseConstraint (.copy slot source)) assignment =
      assignment.getD slot 0 - assignment.getD source 0 := by
  -- Expand the two linear monomials and regroup them as a single difference.
  rw [baseConstraint, evalConstraint_eq]
  simpa [Constraint.ofData, LinearTerm.ofData, evalLinearTerms, evalQuadraticTerms, sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm]

/-- The base constraint of an addition gate evaluates to the target slot
minus the sum of the two input slots. -/
private lemma eval_baseConstraint_add (slot lhs rhs : ℕ) (assignment : List ℤ) :
    evalConstraint (baseConstraint (.add slot lhs rhs)) assignment =
      assignment.getD slot 0 - assignment.getD lhs 0 - assignment.getD rhs 0 := by
  -- Expand the three linear monomials and group them as the intended additivity equation.
  rw [baseConstraint, evalConstraint_eq]
  simpa [Constraint.ofData, LinearTerm.ofData, evalLinearTerms, evalQuadraticTerms, sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm]

/-- The base constraint of a multiplication gate evaluates to the target
slot minus the product of the two input slots. -/
private lemma eval_baseConstraint_mul (slot lhs rhs : ℕ) (assignment : List ℤ) :
    evalConstraint (baseConstraint (.mul slot lhs rhs)) assignment =
      assignment.getD slot 0 - assignment.getD lhs 0 * assignment.getD rhs 0 := by
  -- The only quadratic monomial in this gate already records the required product relation.
  rw [baseConstraint, evalConstraint_eq]
  simpa [Constraint.ofData, LinearTerm.ofData, QuadraticTerm.ofData, evalLinearTerms,
    evalQuadraticTerms, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The base constraint of a nonnegativity gate evaluates to the negative
of the guarded slot. -/
private lemma eval_baseConstraint_nonneg (slot : ℕ) (assignment : List ℤ) :
    evalConstraint (baseConstraint (.nonneg slot)) assignment =
      -assignment.getD slot 0 := by
  -- The compiled inequality is exactly `-x_slot ≤ 0`.
  rw [baseConstraint, evalConstraint_eq]
  simpa [Constraint.ofData, LinearTerm.ofData, evalLinearTerms, evalQuadraticTerms]

/-- Satisfying the compiled inequalities of one straight-line gate is
equivalent to satisfying its intended arithmetic meaning. -/
lemma compile_correct (gate : StraightLineGate) (assignment : List ℤ) :
    (∀ constraint ∈ gate.compile, evalConstraint constraint assignment ≤ 0) ↔
      gate.holds assignment := by
  cases gate with
  | const slot value =>
      -- The paired inequalities force the base constraint to evaluate to zero.
      constructor
      · intro hCompiled
        have hZero :
            evalConstraint (baseConstraint (.const slot value)) assignment = 0 :=
          (equationConstraints_correct _ _).1 hCompiled
        rw [eval_baseConstraint_const] at hZero
        simpa [holds] using sub_eq_zero.mp hZero
      · intro hGate
        apply (equationConstraints_correct _ _).2
        rw [eval_baseConstraint_const]
        exact sub_eq_zero.mpr hGate
  | copy slot source =>
      constructor
      · intro hCompiled
        have hZero :
            evalConstraint (baseConstraint (.copy slot source)) assignment = 0 :=
          (equationConstraints_correct _ _).1 hCompiled
        rw [eval_baseConstraint_copy] at hZero
        simpa [holds] using sub_eq_zero.mp hZero
      · intro hGate
        apply (equationConstraints_correct _ _).2
        rw [eval_baseConstraint_copy]
        exact sub_eq_zero.mpr hGate
  | add slot lhs rhs =>
      constructor
      · intro hCompiled
        have hZero :
            evalConstraint (baseConstraint (.add slot lhs rhs)) assignment = 0 :=
          (equationConstraints_correct _ _).1 hCompiled
        rw [eval_baseConstraint_add] at hZero
        have hZero' :
            assignment.getD slot 0 -
                (assignment.getD lhs 0 + assignment.getD rhs 0) = 0 := by
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hZero
        simpa [holds] using sub_eq_zero.mp hZero'
      · intro hGate
        apply (equationConstraints_correct _ _).2
        rw [eval_baseConstraint_add]
        have hZero :
            assignment.getD slot 0 -
                (assignment.getD lhs 0 + assignment.getD rhs 0) = 0 :=
          sub_eq_zero.mpr hGate
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hZero
  | mul slot lhs rhs =>
      constructor
      · intro hCompiled
        have hZero :
            evalConstraint (baseConstraint (.mul slot lhs rhs)) assignment = 0 :=
          (equationConstraints_correct _ _).1 hCompiled
        rw [eval_baseConstraint_mul] at hZero
        simpa [holds] using sub_eq_zero.mp hZero
      · intro hGate
        apply (equationConstraints_correct _ _).2
        rw [eval_baseConstraint_mul]
        exact sub_eq_zero.mpr hGate
  | nonneg slot =>
      constructor
      · intro hCompiled
        have hNonpos :
            evalConstraint (baseConstraint (.nonneg slot)) assignment ≤ 0 :=
          hCompiled _ (by simp [compile])
        rw [eval_baseConstraint_nonneg] at hNonpos
        exact neg_nonpos.mp hNonpos
      · intro hGate
        intro constraint hMem
        simp only [compile, List.mem_singleton] at hMem
        subst hMem
        rw [eval_baseConstraint_nonneg]
        exact neg_nonpos.mpr hGate

end StraightLineGate

/-- Compile a list of straight-line gates to the concatenated list of
coded quadratic inequalities. -/
def compileBlock : List StraightLineGate → List Constraint
  | [] => []
  | gate :: gates => gate.compile ++ compileBlock gates

/-- Semantic satisfaction of a straight-line block by an integral slot
assignment. -/
def blockHolds (assignment : List ℤ) : List StraightLineGate → Prop
  | [] => True
  | gate :: gates => gate.holds assignment ∧ blockHolds assignment gates

/-- Compiling a nonempty straight-line block yields a nonempty constraint
list, so the later feasibility wrapper only has to supply slot bounds. -/
lemma compileBlock_ne_nil_of_ne_nil {gates : List StraightLineGate} (hGates : gates ≠ []) :
    compileBlock gates ≠ [] := by
  cases gates with
  | nil =>
      contradiction
  | cons gate gates =>
      simp [compileBlock, StraightLineGate.compile_ne_nil]

/-- Satisfying the compiled quadratic block is equivalent to satisfying
all intended gate equalities and nonnegativity conditions on the same slot assignment. -/
lemma straightLineBlock_correct (gates : List StraightLineGate) (assignment : List ℤ) :
    (∀ constraint ∈ compileBlock gates, evalConstraint constraint assignment ≤ 0) ↔
      blockHolds assignment gates := by
  induction gates with
  | nil =>
      simp [compileBlock, blockHolds]
  | cons gate gates ih =>
      -- Split the compiled block into the head gate and the already certified tail block.
      constructor
      · intro hCompiled
        refine ⟨?_, ?_⟩
        · exact (StraightLineGate.compile_correct gate assignment).1
            (fun constraint hMem ↦ hCompiled constraint (by simp [compileBlock, hMem]))
        · exact ih.1
            (fun constraint hMem ↦ hCompiled constraint (by simp [compileBlock, hMem]))
      · rintro ⟨hGate, hTail⟩ constraint hMem
        rcases List.mem_append.1 hMem with hGateMem | hTailMem
        · exact (StraightLineGate.compile_correct gate assignment).2 hGate constraint hGateMem
        · exact ih.2 hTail constraint hTailMem

/-- The slot references appearing in one straight-line gate stay within a
declared variable range. -/
def StraightLineGate.InRange (variableCount : ℕ) : StraightLineGate → Prop
  | .const slot _ => slot < variableCount
  | .copy slot source => slot < variableCount ∧ source < variableCount
  | .add slot lhs rhs => slot < variableCount ∧ lhs < variableCount ∧ rhs < variableCount
  | .mul slot lhs rhs => slot < variableCount ∧ lhs < variableCount ∧ rhs < variableCount
  | .nonneg slot => slot < variableCount

/-- Every linear term created by compiling one in-range gate stays within
the declared slot range. -/
private lemma linearTerm_inRange_of_mem_compile {variableCount : ℕ} {gate : StraightLineGate}
    (hGate : gate.InRange variableCount) {constraint : Constraint} {term : LinearTerm}
    (hConstraint : constraint ∈ gate.compile) (hTerm : term ∈ constraint.linearTerms) :
    term.index < variableCount := by
  -- Each gate compiles to a tiny fixed list of constraints, so a case split reduces the range
  -- check to the corresponding slot hypotheses.
  cases gate with
  | const slot value =>
      simp [StraightLineGate.compile, Constraint.asEquation] at hConstraint
      rcases hConstraint with rfl | rfl
      · simp [StraightLineGate.baseConstraint, Constraint.ofData, LinearTerm.ofData] at hTerm
        rcases hTerm with rfl
        simpa [StraightLineGate.InRange, LinearTerm.ofData] using hGate
      · simp [StraightLineGate.baseConstraint, Constraint.negate, Constraint.ofData,
          LinearTerm.ofData, LinearTerm.negate] at hTerm
        rcases hTerm with rfl
        simpa [StraightLineGate.InRange, LinearTerm.ofData, LinearTerm.negate] using hGate
  | copy slot source =>
      simp [StraightLineGate.compile, Constraint.asEquation] at hConstraint
      rcases hConstraint with rfl | rfl
      · simp [StraightLineGate.baseConstraint, Constraint.ofData, LinearTerm.ofData] at hTerm
        rcases hTerm with rfl | rfl
        · exact hGate.1
        · exact hGate.2
      · simp [StraightLineGate.baseConstraint, Constraint.negate, Constraint.ofData,
          LinearTerm.ofData, LinearTerm.negate] at hTerm
        rcases hTerm with rfl | rfl
        · exact hGate.1
        · exact hGate.2
  | add slot lhs rhs =>
      simp [StraightLineGate.compile, Constraint.asEquation] at hConstraint
      rcases hConstraint with rfl | rfl
      · simp [StraightLineGate.baseConstraint, Constraint.ofData, LinearTerm.ofData] at hTerm
        rcases hTerm with rfl | rfl | rfl
        · exact hGate.1
        · exact hGate.2.1
        · exact hGate.2.2
      · simp [StraightLineGate.baseConstraint, Constraint.negate, Constraint.ofData,
          LinearTerm.ofData, LinearTerm.negate] at hTerm
        rcases hTerm with rfl | rfl | rfl
        · exact hGate.1
        · exact hGate.2.1
        · exact hGate.2.2
  | mul slot lhs rhs =>
      simp [StraightLineGate.compile, Constraint.asEquation] at hConstraint
      rcases hConstraint with rfl | rfl
      · simp [StraightLineGate.baseConstraint, Constraint.ofData, LinearTerm.ofData] at hTerm
        rcases hTerm with rfl
        exact hGate.1
      · simp [StraightLineGate.baseConstraint, Constraint.negate, Constraint.ofData,
          LinearTerm.ofData, LinearTerm.negate, QuadraticTerm.ofData, QuadraticTerm.negate] at hTerm
        rcases hTerm with rfl
        exact hGate.1
  | nonneg slot =>
      simp [StraightLineGate.compile] at hConstraint
      subst hConstraint
      simp [StraightLineGate.baseConstraint, Constraint.ofData, LinearTerm.ofData] at hTerm
      rcases hTerm with rfl
      simpa [StraightLineGate.InRange] using hGate

/-- Every quadratic term created by compiling one in-range gate stays
within the declared slot range. -/
private lemma quadraticTerm_inRange_of_mem_compile {variableCount : ℕ} {gate : StraightLineGate}
    (hGate : gate.InRange variableCount) {constraint : Constraint} {term : QuadraticTerm}
    (hConstraint : constraint ∈ gate.compile) (hTerm : term ∈ constraint.quadraticTerms) :
    term.leftIndex < variableCount ∧ term.rightIndex < variableCount := by
  -- Only multiplication gates contribute quadratic monomials, and their two source slots are
  -- already recorded in the gate-range hypothesis.
  cases gate with
  | const slot value =>
      simp [StraightLineGate.compile, Constraint.asEquation] at hConstraint
      rcases hConstraint with rfl | rfl <;>
        simp [StraightLineGate.baseConstraint, Constraint.ofData, Constraint.negate,
          LinearTerm.ofData, LinearTerm.negate] at hTerm
  | copy slot source =>
      simp [StraightLineGate.compile, Constraint.asEquation] at hConstraint
      rcases hConstraint with rfl | rfl <;>
        simp [StraightLineGate.baseConstraint, Constraint.ofData, Constraint.negate,
          LinearTerm.ofData, LinearTerm.negate] at hTerm
  | add slot lhs rhs =>
      simp [StraightLineGate.compile, Constraint.asEquation] at hConstraint
      rcases hConstraint with rfl | rfl <;>
        simp [StraightLineGate.baseConstraint, Constraint.ofData, Constraint.negate,
          LinearTerm.ofData, LinearTerm.negate] at hTerm
  | mul slot lhs rhs =>
      simp [StraightLineGate.compile, Constraint.asEquation] at hConstraint
      rcases hConstraint with rfl | rfl
      · simp [StraightLineGate.baseConstraint, Constraint.ofData, QuadraticTerm.ofData] at hTerm
        rcases hTerm with rfl
        exact ⟨hGate.2.1, hGate.2.2⟩
      · simp [StraightLineGate.baseConstraint, Constraint.negate, Constraint.ofData,
          QuadraticTerm.ofData, QuadraticTerm.negate, LinearTerm.ofData, LinearTerm.negate] at hTerm
        rcases hTerm with rfl
        exact ⟨hGate.2.1, hGate.2.2⟩
  | nonneg slot =>
      simp [StraightLineGate.compile] at hConstraint
      subst hConstraint
      simp [StraightLineGate.baseConstraint, Constraint.ofData] at hTerm

/-- Every linear term in a compiled in-range straight-line block stays
within the declared slot range. -/
private lemma compileBlock_linearTerms_inRange {variableCount : ℕ} {gates : List StraightLineGate}
    (hRange : ∀ gate ∈ gates, gate.InRange variableCount) {constraint : Constraint}
    {term : LinearTerm} (hConstraint : constraint ∈ compileBlock gates)
    (hTerm : term ∈ constraint.linearTerms) :
    term.index < variableCount := by
  revert hRange
  induction gates with
  | nil =>
      intro hRange
      simpa [compileBlock] using hConstraint
  | cons gate gates ih =>
      intro hRange
      -- Split the compiled constraint membership into the head gate and the tail block.
      rcases List.mem_append.1 hConstraint with hHead | hTail
      · exact linearTerm_inRange_of_mem_compile (hRange gate (by simp)) hHead hTerm
      · exact ih hTail (fun gate' hGate' ↦ hRange gate' (by simp [hGate']))

/-- Every quadratic term in a compiled in-range straight-line block stays
within the declared slot range. -/
private lemma compileBlock_quadraticTerms_inRange {variableCount : ℕ}
    {gates : List StraightLineGate} (hRange : ∀ gate ∈ gates, gate.InRange variableCount)
    {constraint : Constraint} {term : QuadraticTerm}
    (hConstraint : constraint ∈ compileBlock gates) (hTerm : term ∈ constraint.quadraticTerms) :
    term.leftIndex < variableCount ∧ term.rightIndex < variableCount := by
  revert hRange
  induction gates with
  | nil =>
      intro hRange
      simpa [compileBlock] using hConstraint
  | cons gate gates ih =>
      intro hRange
      -- The quadratic range check also decomposes into the head gate or the recursive tail block.
      rcases List.mem_append.1 hConstraint with hHead | hTail
      · exact quadraticTerm_inRange_of_mem_compile (hRange gate (by simp)) hHead hTerm
      · exact ih hTail (fun gate' hGate' ↦ hRange gate' (by simp [hGate']))

/-- Package a compiled straight-line block as one quadratic-feasibility
instance. -/
def blockInstance (variableCount : ℕ) (gates : List StraightLineGate) : Code :=
  Code.ofData variableCount (compileBlock gates)

/-- Solving the packaged straight-line instance is equivalent to finding
an integral slot assignment satisfying the intended gate semantics. -/
lemma straightLineInstance_correct {variableCount : ℕ} {gates : List StraightLineGate}
    (hVariableCount : 0 < variableCount) (hGates : gates ≠ [])
    (hRange : ∀ gate ∈ gates, gate.InRange variableCount) :
    hasSolution (blockInstance variableCount gates) ↔
      ∃ assignment : List ℤ, assignment.length = variableCount ∧ blockHolds assignment gates := by
  -- Unfold the packaged instance once, then discharge well-formedness from the shared slot-range
  -- hypotheses and reuse the block semantics theorem for the actual constraints.
  simp only [hasSolution_iff, blockInstance, Code.ofData_variableCount, Code.ofData_constraints]
  constructor
  · rintro ⟨_, _, _, _, assignment, hLength, hConstraints⟩
    exact ⟨assignment, hLength, (straightLineBlock_correct gates assignment).1 hConstraints⟩
  · rintro ⟨assignment, hLength, hBlock⟩
    refine ⟨hVariableCount, compileBlock_ne_nil_of_ne_nil hGates, ?_, ?_, assignment, hLength, ?_⟩
    · intro constraint hConstraint term hTerm
      exact compileBlock_linearTerms_inRange hRange hConstraint hTerm
    · intro constraint hConstraint term hTerm
      exact compileBlock_quadraticTerms_inRange hRange hConstraint hTerm
    · exact (straightLineBlock_correct gates assignment).2 hBlock

/-- Enlarging the declared slot range preserves gate well-formedness. -/
lemma StraightLineGate.InRange.mono {gate : StraightLineGate} {a b : ℕ}
    (h : gate.InRange a) (hab : a ≤ b) : gate.InRange b := by
  cases gate <;> simp only [StraightLineGate.InRange] at h ⊢ <;> omega

/-- Block satisfaction distributes over concatenation of gate lists. -/
lemma blockHolds_append (assignment : List ℤ) (left right : List StraightLineGate) :
    blockHolds assignment (left ++ right) ↔
      blockHolds assignment left ∧ blockHolds assignment right := by
  induction left with
  | nil =>
      simp [blockHolds]
  | cons gate gates ih =>
      simp [blockHolds, ih, and_assoc]

/-- Appending values after every slot read by a gate preserves whether
that gate holds. -/
lemma StraightLineGate.holds_append_iff {gate : StraightLineGate} {assignment extension : List ℤ}
    (hRange : gate.InRange assignment.length) :
    gate.holds (assignment ++ extension) ↔ gate.holds assignment := by
  cases gate with
  | const slot value =>
      simp only [StraightLineGate.holds, StraightLineGate.InRange] at hRange ⊢
      rw [List.getD_append _ _ _ _ hRange]
  | copy slot source =>
      simp only [StraightLineGate.holds, StraightLineGate.InRange] at hRange ⊢
      rw [List.getD_append _ _ _ _ hRange.1,
        List.getD_append _ _ _ _ hRange.2]
  | add slot lhs rhs =>
      simp only [StraightLineGate.holds, StraightLineGate.InRange] at hRange ⊢
      rw [List.getD_append _ _ _ _ hRange.1,
        List.getD_append _ _ _ _ hRange.2.1,
        List.getD_append _ _ _ _ hRange.2.2]
  | mul slot lhs rhs =>
      simp only [StraightLineGate.holds, StraightLineGate.InRange] at hRange ⊢
      rw [List.getD_append _ _ _ _ hRange.1,
        List.getD_append _ _ _ _ hRange.2.1,
        List.getD_append _ _ _ _ hRange.2.2]
  | nonneg slot =>
      simp only [StraightLineGate.holds, StraightLineGate.InRange] at hRange ⊢
      rw [List.getD_append _ _ _ _ hRange]

/-- Appending values after every slot read by a block preserves block
satisfaction. -/
lemma blockHolds_append_assignment {gates : List StraightLineGate}
    {assignment extension : List ℤ}
    (hRange : ∀ gate ∈ gates, gate.InRange assignment.length) :
    blockHolds (assignment ++ extension) gates ↔ blockHolds assignment gates := by
  induction gates with
  | nil =>
      simp [blockHolds]
  | cons gate gates ih =>
      rw [blockHolds, blockHolds, StraightLineGate.holds_append_iff]
      · rw [ih]
        exact fun gate' hGate' ↦ hRange gate' (List.mem_cons_of_mem gate hGate')
      · exact hRange gate List.mem_cons_self

/-- A list of nonnegativity gates holds exactly when every indexed slot
is nonnegative. -/
lemma blockHolds_map_nonneg (assignment : List ℤ) (indices : List ℕ) :
    blockHolds assignment (indices.map StraightLineGate.nonneg) ↔
      ∀ index ∈ indices, 0 ≤ assignment.getD index 0 := by
  induction indices with
  | nil =>
      simp [blockHolds]
  | cons index indices ih =>
      simp [blockHolds, StraightLineGate.holds, ih]

end QuadraticIntegerFeasibility
