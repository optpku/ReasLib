/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.QuadraticIntegerFeasibility.StraightLine
import Mathlib.Data.List.GetD

/-!
# Arithmetic expressions for quadratic feasibility

Integer expressions built from source slots, constants, addition, and
multiplication compile to straight-line gate equations using fresh slots for
intermediate values. When all source slots precede the fresh slots, any
assignment satisfying the gate equations gives the expression value in the
output slot. Executing the gates extends the source assignment to a satisfying
assignment.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.3.3.
-/

@[expose] public section

namespace QuadraticIntegerFeasibility

/-- Arithmetic expressions use source slots, integer constants, addition,
and multiplication, exactly the operations supported by `StraightLineGate`. -/
inductive ArithmeticExpression where
  | source (slot : ℕ)
  | const (value : ℤ)
  | add (left right : ArithmeticExpression)
  | mul (left right : ArithmeticExpression)

namespace ArithmeticExpression

/-- Evaluate an arithmetic expression on an integral slot assignment. -/
def eval (assignment : List ℤ) : ArithmeticExpression → ℤ
  | .source slot => assignment.getD slot 0
  | .const value => value
  | .add left right => left.eval assignment + right.eval assignment
  | .mul left right => left.eval assignment * right.eval assignment

/-- Every source slot read by an expression lies below a fixed boundary. -/
def SourcesBelow (bound : ℕ) : ArithmeticExpression → Prop
  | .source slot => slot < bound
  | .const _ => True
  | .add left right => left.SourcesBelow bound ∧ right.SourcesBelow bound
  | .mul left right => left.SourcesBelow bound ∧ right.SourcesBelow bound

/-- Increasing the source boundary preserves the source-range property. -/
lemma sourcesBelow_mono {expression : ArithmeticExpression} {a b : ℕ}
    (hab : a ≤ b) (h : expression.SourcesBelow a) : expression.SourcesBelow b := by
  induction expression with
  | source slot =>
      -- A source already below `a` is also below the larger boundary `b`.
      exact lt_of_lt_of_le h hab
  | const value =>
      trivial
  | add left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩
  | mul left right ihLeft ihRight =>
      exact ⟨ihLeft h.1, ihRight h.2⟩

/-- Appending values after all source slots does not change expression
evaluation. -/
lemma eval_append {expression : ArithmeticExpression} {assignment extension : List ℤ}
    {bound : ℕ} (hSources : expression.SourcesBelow bound)
    (hBound : bound ≤ assignment.length) :
    expression.eval (assignment ++ extension) = expression.eval assignment := by
  induction expression with
  | source slot =>
      -- The requested source lies in the original prefix, so `getD` ignores the extension.
      exact List.getD_append _ _ _ _ (lt_of_lt_of_le hSources hBound)
  | const value =>
      rfl
  | add left right ihLeft ihRight =>
      simp only [eval, ihLeft hSources.1, ihRight hSources.2]
  | mul left right ihLeft ihRight =>
      simp only [eval, ihLeft hSources.1, ihRight hSources.2]

/-- The expression for a natural power of one source slot. -/
def power (slot : ℕ) : ℕ → ArithmeticExpression
  | 0 => .const 1
  | exponent + 1 => .mul (.source slot) (power slot exponent)

/-- Expression evaluation computes the expected power. -/
lemma eval_power (slot exponent : ℕ) (assignment : List ℤ) :
    (power slot exponent).eval assignment = assignment.getD slot 0 ^ exponent := by
  induction exponent with
  | zero =>
      simp [power, eval]
  | succ exponent ih =>
      -- Peel off one multiplication and use the recursively computed lower power.
      simp [power, eval, ih, pow_succ, mul_comm]

/-- A power expression reads only its single declared source slot. -/
lemma sourcesBelow_power {slot bound exponent : ℕ} (hSlot : slot < bound) :
    (power slot exponent).SourcesBelow bound := by
  induction exponent with
  | zero =>
      trivial
  | succ exponent ih =>
      -- The successor power reads the same source once more and then reuses the lower power.
      exact ⟨hSlot, ih⟩

/-- The output of compiling an expression records the next free slot, its
result slot, and the generated straight-line gates. -/
structure Compilation where
  nextSlot : ℕ
  outputSlot : ℕ
  gates : List StraightLineGate

/-- Compile an expression using only fresh output slots at or above
`nextSlot`. -/
def compile : ArithmeticExpression → ℕ → Compilation
  | .source slot, nextSlot => ⟨nextSlot, slot, []⟩
  | .const value, nextSlot => ⟨nextSlot + 1, nextSlot, [.const nextSlot value]⟩
  | .add left right, nextSlot =>
      let leftCode := compile left nextSlot
      let rightCode := compile right leftCode.nextSlot
      ⟨rightCode.nextSlot + 1, rightCode.nextSlot,
        leftCode.gates ++ rightCode.gates ++
          [.add rightCode.nextSlot leftCode.outputSlot rightCode.outputSlot]⟩
  | .mul left right, nextSlot =>
      let leftCode := compile left nextSlot
      let rightCode := compile right leftCode.nextSlot
      ⟨rightCode.nextSlot + 1, rightCode.nextSlot,
        leftCode.gates ++ rightCode.gates ++
          [.mul rightCode.nextSlot leftCode.outputSlot rightCode.outputSlot]⟩

/-- Compilation never moves the next-free-slot boundary backwards. -/
lemma le_compile_nextSlot (expression : ArithmeticExpression) (nextSlot : ℕ) :
    nextSlot ≤ (compile expression nextSlot).nextSlot := by
  induction expression generalizing nextSlot with
  | source slot =>
      exact le_rfl
  | const value =>
      simp [compile]
  | add left right ihLeft ihRight =>
      simp only [compile]
      exact le_trans (ihLeft nextSlot) (le_trans (ihRight _) (Nat.le_succ _))
  | mul left right ihLeft ihRight =>
      simp only [compile]
      exact le_trans (ihLeft nextSlot) (le_trans (ihRight _) (Nat.le_succ _))

/-- The result slot of a compiled expression lies below its returned
next-free-slot boundary. -/
lemma compile_outputSlot_lt {expression : ArithmeticExpression} {nextSlot : ℕ}
    (hSources : expression.SourcesBelow nextSlot) :
    (compile expression nextSlot).outputSlot < (compile expression nextSlot).nextSlot := by
  induction expression generalizing nextSlot with
  | source slot =>
      exact hSources
  | const value =>
      simp [compile]
  | add left right ihLeft ihRight =>
      simp [compile]
  | mul left right ihLeft ihRight =>
      simp [compile]

/-- Every gate emitted by expression compilation refers only to slots
strictly below the returned next-free-slot boundary. -/
lemma compile_gates_inRange {expression : ArithmeticExpression} {nextSlot : ℕ}
    (hSources : expression.SourcesBelow nextSlot) :
    ∀ gate ∈ (compile expression nextSlot).gates,
      gate.InRange (compile expression nextSlot).nextSlot := by
  induction expression generalizing nextSlot with
  | source slot =>
      simp [compile]
  | const value =>
      simp [compile, StraightLineGate.InRange]
  | add left right ihLeft ihRight =>
      have hLeftNext : nextSlot ≤ (compile left nextSlot).nextSlot :=
        le_compile_nextSlot left nextSlot
      have hRightSources : right.SourcesBelow (compile left nextSlot).nextSlot :=
        sourcesBelow_mono hLeftNext hSources.2
      have hLeftOutput := compile_outputSlot_lt hSources.1
      have hRightOutput := compile_outputSlot_lt hRightSources
      have hRightNext :
          (compile left nextSlot).nextSlot ≤
            (compile right (compile left nextSlot).nextSlot).nextSlot :=
        le_compile_nextSlot right _
      have hLeftRange := ihLeft hSources.1
      have hRightRange := ihRight hRightSources
      intro gate hGate
      simp only [compile, List.mem_append, List.mem_singleton] at hGate ⊢
      rcases hGate with (hGate | hGate) | rfl
      · exact StraightLineGate.InRange.mono (hLeftRange gate hGate)
          (Nat.le_trans (le_compile_nextSlot right _) (Nat.le_succ _))
      · exact StraightLineGate.InRange.mono (hRightRange gate hGate) (Nat.le_succ _)
      · exact ⟨Nat.lt_succ_self _,
          lt_of_lt_of_le (lt_of_lt_of_le hLeftOutput hRightNext) (Nat.le_succ _),
          lt_trans hRightOutput (Nat.lt_succ_self _)⟩
  | mul left right ihLeft ihRight =>
      have hLeftNext : nextSlot ≤ (compile left nextSlot).nextSlot :=
        le_compile_nextSlot left nextSlot
      have hRightSources : right.SourcesBelow (compile left nextSlot).nextSlot :=
        sourcesBelow_mono hLeftNext hSources.2
      have hLeftOutput := compile_outputSlot_lt hSources.1
      have hRightOutput := compile_outputSlot_lt hRightSources
      have hRightNext :
          (compile left nextSlot).nextSlot ≤
            (compile right (compile left nextSlot).nextSlot).nextSlot :=
        le_compile_nextSlot right _
      have hLeftRange := ihLeft hSources.1
      have hRightRange := ihRight hRightSources
      intro gate hGate
      simp only [compile, List.mem_append, List.mem_singleton] at hGate ⊢
      rcases hGate with (hGate | hGate) | rfl
      · exact StraightLineGate.InRange.mono (hLeftRange gate hGate)
          (Nat.le_trans (le_compile_nextSlot right _) (Nat.le_succ _))
      · exact StraightLineGate.InRange.mono (hRightRange gate hGate) (Nat.le_succ _)
      · exact ⟨Nat.lt_succ_self _,
          lt_of_lt_of_le (lt_of_lt_of_le hLeftOutput hRightNext) (Nat.le_succ _),
          lt_trans hRightOutput (Nat.lt_succ_self _)⟩

/-- All compiled gate equations determine the output slot as the value of
the source expression on the same assignment. -/
lemma compile_correct {expression : ArithmeticExpression} {nextSlot : ℕ}
    (hSources : expression.SourcesBelow nextSlot) (assignment : List ℤ)
    (hBlock : blockHolds assignment (compile expression nextSlot).gates) :
    assignment.getD (compile expression nextSlot).outputSlot 0 = expression.eval assignment := by
  induction expression generalizing nextSlot with
  | source slot =>
      rfl
  | const value =>
      simpa [compile, blockHolds, StraightLineGate.holds, eval] using hBlock
  | add left right ihLeft ihRight =>
      have hLeftNext : nextSlot ≤ (compile left nextSlot).nextSlot :=
        le_compile_nextSlot left nextSlot
      have hRightSources : right.SourcesBelow (compile left nextSlot).nextSlot :=
        sourcesBelow_mono hLeftNext hSources.2
      have hSplit := (blockHolds_append assignment
        ((compile left nextSlot).gates ++
          (compile right (compile left nextSlot).nextSlot).gates)
        [.add (compile right (compile left nextSlot).nextSlot).nextSlot
          (compile left nextSlot).outputSlot
          (compile right (compile left nextSlot).nextSlot).outputSlot]).1
          (by simpa only [compile] using hBlock)
      have hCore := (blockHolds_append assignment
        (compile left nextSlot).gates
        (compile right (compile left nextSlot).nextSlot).gates).1 hSplit.1
      have hGate :
          (StraightLineGate.add (compile right (compile left nextSlot).nextSlot).nextSlot
            (compile left nextSlot).outputSlot
            (compile right (compile left nextSlot).nextSlot).outputSlot).holds assignment := by
        simpa [blockHolds] using hSplit.2
      rw [show (compile (.add left right) nextSlot).outputSlot =
          (compile right (compile left nextSlot).nextSlot).nextSlot by rfl]
      rw [hGate, ihLeft hSources.1 hCore.1, ihRight hRightSources hCore.2]
      rfl
  | mul left right ihLeft ihRight =>
      have hLeftNext : nextSlot ≤ (compile left nextSlot).nextSlot :=
        le_compile_nextSlot left nextSlot
      have hRightSources : right.SourcesBelow (compile left nextSlot).nextSlot :=
        sourcesBelow_mono hLeftNext hSources.2
      have hSplit := (blockHolds_append assignment
        ((compile left nextSlot).gates ++
          (compile right (compile left nextSlot).nextSlot).gates)
        [.mul (compile right (compile left nextSlot).nextSlot).nextSlot
          (compile left nextSlot).outputSlot
          (compile right (compile left nextSlot).nextSlot).outputSlot]).1
          (by simpa only [compile] using hBlock)
      have hCore := (blockHolds_append assignment
        (compile left nextSlot).gates
        (compile right (compile left nextSlot).nextSlot).gates).1 hSplit.1
      have hGate :
          (StraightLineGate.mul (compile right (compile left nextSlot).nextSlot).nextSlot
            (compile left nextSlot).outputSlot
            (compile right (compile left nextSlot).nextSlot).outputSlot).holds assignment := by
        simpa [blockHolds] using hSplit.2
      rw [show (compile (.mul left right) nextSlot).outputSlot =
          (compile right (compile left nextSlot).nextSlot).nextSlot by rfl]
      rw [hGate, ihLeft hSources.1 hCore.1, ihRight hRightSources hCore.2]
      rfl

/-- Construct the extended assignment obtained by executing every gate
emitted for an arithmetic expression. -/
def realize : ArithmeticExpression → ℕ → List ℤ → List ℤ
  | .source _, _, assignment => assignment
  | .const value, _, assignment => assignment ++ [value]
  | .add left right, nextSlot, assignment =>
      let leftCode := compile left nextSlot
      let leftAssignment := realize left nextSlot assignment
      let rightCode := compile right leftCode.nextSlot
      let rightAssignment := realize right leftCode.nextSlot leftAssignment
      rightAssignment ++
        [rightAssignment.getD leftCode.outputSlot 0 +
          rightAssignment.getD rightCode.outputSlot 0]
  | .mul left right, nextSlot, assignment =>
      let leftCode := compile left nextSlot
      let leftAssignment := realize left nextSlot assignment
      let rightCode := compile right leftCode.nextSlot
      let rightAssignment := realize right leftCode.nextSlot leftAssignment
      rightAssignment ++
        [rightAssignment.getD leftCode.outputSlot 0 *
          rightAssignment.getD rightCode.outputSlot 0]

/-- Expression execution only appends fresh values to its input
assignment. -/
lemma exists_eq_append_realize (expression : ArithmeticExpression) (nextSlot : ℕ)
    (assignment : List ℤ) :
    ∃ extension, realize expression nextSlot assignment = assignment ++ extension := by
  induction expression generalizing nextSlot assignment with
  | source slot =>
      exact ⟨[], by simp [realize]⟩
  | const value =>
      exact ⟨[value], rfl⟩
  | add left right ihLeft ihRight =>
      obtain ⟨leftExtension, hLeft⟩ := ihLeft nextSlot assignment
      obtain ⟨rightExtension, hRight⟩ :=
        ihRight (compile left nextSlot).nextSlot (realize left nextSlot assignment)
      refine ⟨leftExtension ++ rightExtension ++
        [(realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment)).getD
            (compile left nextSlot).outputSlot 0 +
          (realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment)).getD
            (compile right (compile left nextSlot).nextSlot).outputSlot 0], ?_⟩
      rw [realize, hRight, hLeft]
      simp only [List.append_assoc]
  | mul left right ihLeft ihRight =>
      obtain ⟨leftExtension, hLeft⟩ := ihLeft nextSlot assignment
      obtain ⟨rightExtension, hRight⟩ :=
        ihRight (compile left nextSlot).nextSlot (realize left nextSlot assignment)
      refine ⟨leftExtension ++ rightExtension ++
        [(realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment)).getD
            (compile left nextSlot).outputSlot 0 *
          (realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment)).getD
            (compile right (compile left nextSlot).nextSlot).outputSlot 0], ?_⟩
      rw [realize, hRight, hLeft]
      simp only [List.append_assoc]

/-- Executing a compilation extends an assignment to exactly its returned
next-free-slot boundary. -/
lemma length_realize {expression : ArithmeticExpression} {nextSlot : ℕ} {assignment : List ℤ}
    (hLength : assignment.length = nextSlot) :
    (realize expression nextSlot assignment).length = (compile expression nextSlot).nextSlot := by
  induction expression generalizing nextSlot assignment with
  | source slot =>
      simpa [realize, compile] using hLength
  | const value =>
      simp [realize, compile, hLength]
  | add left right ihLeft ihRight =>
      have hLeft := ihLeft hLength
      have hRight := ihRight hLeft
      simpa [realize, compile, hRight]
  | mul left right ihLeft ihRight =>
      have hLeft := ihLeft hLength
      have hRight := ihRight hLeft
      simpa [realize, compile, hRight]

/-- Executing the compiler produces an assignment satisfying every
emitted gate. -/
lemma blockHolds_realize {expression : ArithmeticExpression} {nextSlot : ℕ}
    {assignment : List ℤ} (hSources : expression.SourcesBelow nextSlot)
    (hLength : assignment.length = nextSlot) :
    blockHolds (realize expression nextSlot assignment) (compile expression nextSlot).gates := by
  induction expression generalizing nextSlot assignment with
  | source slot =>
      trivial
  | const value =>
      simp only [realize, compile, blockHolds, StraightLineGate.holds, true_and]
      rw [List.getD_append_right]
      · simp [hLength]
      · omega
  | add left right ihLeft ihRight =>
      have hLeftLength := length_realize (expression := left) hLength
      have hLeftNext : nextSlot ≤ (compile left nextSlot).nextSlot :=
        le_compile_nextSlot left nextSlot
      have hRightSources : right.SourcesBelow (compile left nextSlot).nextSlot :=
        sourcesBelow_mono hLeftNext hSources.2
      have hRightLength := length_realize (expression := right) hLeftLength
      have hLeftOutputBound :
          (compile left nextSlot).outputSlot <
            (realize right (compile left nextSlot).nextSlot
              (realize left nextSlot assignment)).length := by
        rw [hRightLength]
        exact lt_of_lt_of_le (compile_outputSlot_lt hSources.1)
          (le_compile_nextSlot right _)
      have hRightOutputBound :
          (compile right (compile left nextSlot).nextSlot).outputSlot <
            (realize right (compile left nextSlot).nextSlot
              (realize left nextSlot assignment)).length := by
        simpa [hRightLength] using compile_outputSlot_lt hRightSources
      have hLeftBlock := ihLeft hSources.1 hLength
      have hRightBlock := ihRight hRightSources hLeftLength
      obtain ⟨rightExtension, hRightAppend⟩ :=
        exists_eq_append_realize right (compile left nextSlot).nextSlot
          (realize left nextSlot assignment)
      have hLeftRange := compile_gates_inRange hSources.1
      have hLeftPreserved :
          blockHolds
            (realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment))
            (compile left nextSlot).gates := by
        rw [hRightAppend, blockHolds_append_assignment]
        · exact hLeftBlock
        · simpa [hLeftLength] using hLeftRange
      have hCore :
          blockHolds
            (realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment))
            ((compile left nextSlot).gates ++
              (compile right (compile left nextSlot).nextSlot).gates) :=
        (blockHolds_append _ _ _).2 ⟨hLeftPreserved, hRightBlock⟩
      have hCoreRange : ∀ gate ∈
          (compile left nextSlot).gates ++
            (compile right (compile left nextSlot).nextSlot).gates,
          gate.InRange
            (realize right (compile left nextSlot).nextSlot
              (realize left nextSlot assignment)).length := by
        intro gate hGate
        rcases List.mem_append.1 hGate with hGate | hGate
        · apply StraightLineGate.InRange.mono (hLeftRange gate hGate)
          rw [hRightLength]
          exact le_compile_nextSlot right _
        · simpa [hRightLength] using compile_gates_inRange hRightSources gate hGate
      rw [show (compile (.add left right) nextSlot).gates =
          (compile left nextSlot).gates ++
            (compile right (compile left nextSlot).nextSlot).gates ++
              [.add (compile right (compile left nextSlot).nextSlot).nextSlot
                (compile left nextSlot).outputSlot
                (compile right (compile left nextSlot).nextSlot).outputSlot] by rfl]
      rw [show realize (.add left right) nextSlot assignment =
          realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment) ++
            [(realize right (compile left nextSlot).nextSlot
                (realize left nextSlot assignment)).getD
                (compile left nextSlot).outputSlot 0 +
              (realize right (compile left nextSlot).nextSlot
                (realize left nextSlot assignment)).getD
                (compile right (compile left nextSlot).nextSlot).outputSlot 0] by rfl]
      apply (blockHolds_append _ _ _).2
      constructor
      · exact (blockHolds_append_assignment hCoreRange).2 hCore
      · simp only [blockHolds, StraightLineGate.holds, true_and]
        constructor
        · rw [List.getD_append _ _ _ _ hLeftOutputBound,
            List.getD_append _ _ _ _ hRightOutputBound,
            List.getD_append_right]
          · rw [hRightLength, Nat.sub_self]
            simp [List.getD]
          · omega
        · trivial
  | mul left right ihLeft ihRight =>
      have hLeftLength := length_realize (expression := left) hLength
      have hLeftNext : nextSlot ≤ (compile left nextSlot).nextSlot :=
        le_compile_nextSlot left nextSlot
      have hRightSources : right.SourcesBelow (compile left nextSlot).nextSlot :=
        sourcesBelow_mono hLeftNext hSources.2
      have hRightLength := length_realize (expression := right) hLeftLength
      have hLeftOutputBound :
          (compile left nextSlot).outputSlot <
            (realize right (compile left nextSlot).nextSlot
              (realize left nextSlot assignment)).length := by
        rw [hRightLength]
        exact lt_of_lt_of_le (compile_outputSlot_lt hSources.1)
          (le_compile_nextSlot right _)
      have hRightOutputBound :
          (compile right (compile left nextSlot).nextSlot).outputSlot <
            (realize right (compile left nextSlot).nextSlot
              (realize left nextSlot assignment)).length := by
        simpa [hRightLength] using compile_outputSlot_lt hRightSources
      have hLeftBlock := ihLeft hSources.1 hLength
      have hRightBlock := ihRight hRightSources hLeftLength
      obtain ⟨rightExtension, hRightAppend⟩ :=
        exists_eq_append_realize right (compile left nextSlot).nextSlot
          (realize left nextSlot assignment)
      have hLeftRange := compile_gates_inRange hSources.1
      have hLeftPreserved :
          blockHolds
            (realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment))
            (compile left nextSlot).gates := by
        rw [hRightAppend, blockHolds_append_assignment]
        · exact hLeftBlock
        · simpa [hLeftLength] using hLeftRange
      have hCore :
          blockHolds
            (realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment))
            ((compile left nextSlot).gates ++
              (compile right (compile left nextSlot).nextSlot).gates) :=
        (blockHolds_append _ _ _).2 ⟨hLeftPreserved, hRightBlock⟩
      have hCoreRange : ∀ gate ∈
          (compile left nextSlot).gates ++
            (compile right (compile left nextSlot).nextSlot).gates,
          gate.InRange
            (realize right (compile left nextSlot).nextSlot
              (realize left nextSlot assignment)).length := by
        intro gate hGate
        rcases List.mem_append.1 hGate with hGate | hGate
        · apply StraightLineGate.InRange.mono (hLeftRange gate hGate)
          rw [hRightLength]
          exact le_compile_nextSlot right _
        · simpa [hRightLength] using compile_gates_inRange hRightSources gate hGate
      rw [show (compile (.mul left right) nextSlot).gates =
          (compile left nextSlot).gates ++
            (compile right (compile left nextSlot).nextSlot).gates ++
              [.mul (compile right (compile left nextSlot).nextSlot).nextSlot
                (compile left nextSlot).outputSlot
                (compile right (compile left nextSlot).nextSlot).outputSlot] by rfl]
      rw [show realize (.mul left right) nextSlot assignment =
          realize right (compile left nextSlot).nextSlot (realize left nextSlot assignment) ++
            [(realize right (compile left nextSlot).nextSlot
                (realize left nextSlot assignment)).getD
                (compile left nextSlot).outputSlot 0 *
              (realize right (compile left nextSlot).nextSlot
                (realize left nextSlot assignment)).getD
                (compile right (compile left nextSlot).nextSlot).outputSlot 0] by rfl]
      apply (blockHolds_append _ _ _).2
      constructor
      · exact (blockHolds_append_assignment hCoreRange).2 hCore
      · simp only [blockHolds, StraightLineGate.holds, true_and]
        constructor
        · rw [List.getD_append _ _ _ _ hLeftOutputBound,
            List.getD_append _ _ _ _ hRightOutputBound,
            List.getD_append_right]
          · rw [hRightLength, Nat.sub_self]
            simp [List.getD]
          · omega
        · trivial

end ArithmeticExpression

end QuadraticIntegerFeasibility
