/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.QuadraticIntegerFeasibility.ArithmeticExpression
public import ReasLib.Optimization.IntegerProgramming.QuadraticIntegerFeasibility.Coding
public import ReasLib.NumberTheory.Hilbert10.PolynomialCode
public import Mathlib.Computability.Partrec
import ReasLib.Computability.Primrec.Int
import Mathlib.Data.List.GetD

/-!
# Polynomial roots as quadratic feasibility instances

A sparse integer polynomial is evaluated by straight-line gates, with a final
equation setting its output to zero. The resulting quadratic instance is
solvable exactly when the polynomial has an integer root. A second construction
enforces nonnegativity on the source slots and fixes the first slot to a given
input. It specializes a fixed polynomial computably and tests for a natural
root with that input.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.3.3.
-/

@[expose] public section

namespace QuadraticIntegerFeasibility

namespace ArithmeticExpression

/-- The expression for a monomial whose first variable has the supplied
source index. -/
def monomialFrom (slot : ℕ) : Hilbert10.MonomialCode → ArithmeticExpression
  | [] => .const 1
  | exponent :: exponents =>
      .mul (power slot exponent) (monomialFrom (slot + 1) exponents)

/-- The expression for one sparse polynomial term. -/
def term (codedTerm : ℤ × Hilbert10.MonomialCode) : ArithmeticExpression :=
  .mul (.const codedTerm.1) (monomialFrom 0 codedTerm.2)

/-- The expression represented by a sparse integer polynomial code. -/
def polynomial : List (ℤ × Hilbert10.MonomialCode) → ArithmeticExpression
  | [] => .const 0
  | codedTerm :: codedTerms => .add (term codedTerm) (polynomial codedTerms)

/-- Functional monomial evaluation exposes the successive source slots. -/
def evalMonomialFrom (slot : ℕ) : Hilbert10.MonomialCode → (ℕ → ℤ) → ℤ
  | [], _ => 1
  | exponent :: exponents, assignment =>
      assignment slot ^ exponent * evalMonomialFrom (slot + 1) exponents assignment

/-- The monomial expression agrees with functional monomial evaluation. -/
lemma eval_monomialFrom (slot : ℕ) (exponents : Hilbert10.MonomialCode)
    (assignment : List ℤ) :
    (monomialFrom slot exponents).eval assignment =
      evalMonomialFrom slot exponents (fun i ↦ assignment.getD i 0) := by
  induction exponents generalizing slot with
  | nil =>
      rfl
  | cons exponent exponents ih =>
      -- Separate the current power and invoke the induction hypothesis on the remaining slots.
      simp [monomialFrom, eval, eval_power, evalMonomialFrom, ih]

/-- A functional assignment that agrees with list lookup from a given
offset gives the same monomial value as the list evaluator. -/
private lemma evalMonomialInt_eq_evalMonomialFrom_of_lookup
    (exponents : Hilbert10.MonomialCode) (assignment : List ℤ) (slot : ℕ)
    (functionalAssignment : ℕ → ℤ)
    (hLookup : ∀ i, functionalAssignment (slot + i) = assignment.getD i 0) :
    Hilbert10.PolynomialCode.evalMonomialInt exponents assignment =
      evalMonomialFrom slot exponents functionalAssignment := by
  induction exponents generalizing assignment slot with
  | nil =>
      rfl
  | cons exponent exponents ih =>
      cases assignment with
      | nil =>
          have hHead : functionalAssignment slot = 0 := by
            simpa using hLookup 0
          have hTail : ∀ i, functionalAssignment (slot + 1 + i) = ([] : List ℤ).getD i 0 := by
            intro i
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hLookup (i + 1)
          -- The empty list and the functional assignment both contribute zero at every source.
          simp only [Hilbert10.PolynomialCode.evalMonomialInt, evalMonomialFrom, hHead]
          rw [← ih [] (slot + 1) hTail]
      | cons value values =>
          have hHead : functionalAssignment slot = value := by
            simpa using hLookup 0
          have hTail : ∀ i, functionalAssignment (slot + 1 + i) = values.getD i 0 := by
            intro i
            calc
              functionalAssignment (slot + 1 + i) =
                  functionalAssignment (slot + (i + 1)) := by
                    congr 1
                    omega
              _ = (value :: values).getD (i + 1) 0 := hLookup (i + 1)
              _ = values.getD i 0 := by simp [List.getD]
          -- Remove the head lookup, then apply the same invariant to the assignment tail.
          simp only [Hilbert10.PolynomialCode.evalMonomialInt, evalMonomialFrom, hHead]
          rw [← ih values (slot + 1) hTail]

/-- List-based and functional monomial evaluation coincide. -/
lemma evalMonomialInt_eq_evalMonomialFrom (exponents : Hilbert10.MonomialCode)
    (assignment : List ℤ) :
    Hilbert10.PolynomialCode.evalMonomialInt exponents assignment =
      evalMonomialFrom 0 exponents (fun i ↦ assignment.getD i 0) := by
  -- Instantiate the offset invariant at zero, where functional lookup is literally list lookup.
  apply evalMonomialInt_eq_evalMonomialFrom_of_lookup
  intro i
  simp

/-- The expression attached to a polynomial code evaluates to its
integer polynomial value. -/
lemma eval_polynomial (codedTerms : List (ℤ × Hilbert10.MonomialCode))
    (assignment : List ℤ) :
    (polynomial codedTerms).eval assignment =
      Hilbert10.PolynomialCode.evalInt ⟨codedTerms⟩ assignment := by
  induction codedTerms with
  | nil =>
      rfl
  | cons codedTerm codedTerms ih =>
      -- Normalize the head monomial and then use the polynomial-tail induction hypothesis.
      rw [Hilbert10.PolynomialCode.evalInt_mk_cons]
      simp only [polynomial, term, eval, eval_monomialFrom,
        ← evalMonomialInt_eq_evalMonomialFrom, ih]

/-- A monomial expression only reads the slots covered by its exponent
vector. -/
lemma sourcesBelow_monomialFrom {slot bound : ℕ} {exponents : Hilbert10.MonomialCode}
    (hBound : slot + exponents.length ≤ bound) :
    (monomialFrom slot exponents).SourcesBelow bound := by
  induction exponents generalizing slot with
  | nil =>
      trivial
  | cons exponent exponents ih =>
      have hSlot : slot < bound := by
        simp only [List.length_cons] at hBound
        omega
      have hTail : slot + 1 + exponents.length ≤ bound := by
        simp only [List.length_cons] at hBound
        omega
      constructor
      · exact sourcesBelow_power hSlot
      · exact ih hTail

/-- The polynomial expression reads only source slots below any declared
bound on the code's arity. -/
lemma sourcesBelow_polynomial {codedTerms : List (ℤ × Hilbert10.MonomialCode)} {bound : ℕ}
    (hBound : ∀ codedTerm ∈ codedTerms, codedTerm.2.length ≤ bound) :
    (polynomial codedTerms).SourcesBelow bound := by
  induction codedTerms with
  | nil =>
      trivial
  | cons codedTerm codedTerms ih =>
      have hTermBound : 0 + codedTerm.2.length ≤ bound := by
        simpa using hBound codedTerm (List.mem_cons_self)
      constructor
      · exact ⟨trivial, sourcesBelow_monomialFrom hTermBound⟩
      · exact ih (fun term hMem ↦ hBound term (by simp [hMem]))

end ArithmeticExpression

/-- The straight-line gates for a polynomial, followed by an equation
forcing the computed output to zero. -/
def polynomialGates (polynomialCode : Hilbert10.PolynomialCode) : List StraightLineGate :=
  let expression := ArithmeticExpression.polynomial polynomialCode.terms
  let compilation := ArithmeticExpression.compile expression polynomialCode.arity
  compilation.gates ++ [.const compilation.outputSlot 0]

/-- Compile an integer polynomial code to a quadratic-feasibility
instance with one slot per source or intermediate value. -/
def polynomialInstance (polynomialCode : Hilbert10.PolynomialCode) : Code :=
  let expression := ArithmeticExpression.polynomial polynomialCode.terms
  let compilation := ArithmeticExpression.compile expression polynomialCode.arity
  blockInstance compilation.nextSlot (polynomialGates polynomialCode)

/-- The polynomial expression reads only the presentation arity declared
by its sparse code. -/
lemma polynomial_sourcesBelow (polynomialCode : Hilbert10.PolynomialCode) :
    (ArithmeticExpression.polynomial polynomialCode.terms).SourcesBelow polynomialCode.arity := by
  apply ArithmeticExpression.sourcesBelow_polynomial
  intro codedTerm hTerm
  exact Hilbert10.PolynomialCode.length_le_arity hTerm

/-- The generated quadratic instance is solvable exactly when the input
integer polynomial code has an integer root. -/
lemma polynomialInstance_correct (polynomialCode : Hilbert10.PolynomialCode) :
    hasSolution (polynomialInstance polynomialCode) ↔ Hilbert10.IntSolvable polynomialCode := by
  let expression := ArithmeticExpression.polynomial polynomialCode.terms
  let compilation := ArithmeticExpression.compile expression polynomialCode.arity
  have hSources : expression.SourcesBelow polynomialCode.arity :=
    polynomial_sourcesBelow polynomialCode
  have hOutput : compilation.outputSlot < compilation.nextSlot :=
    ArithmeticExpression.compile_outputSlot_lt hSources
  have hPositive : 0 < compilation.nextSlot := lt_of_le_of_lt (Nat.zero_le _) hOutput
  have hGates : polynomialGates polynomialCode ≠ [] := by
    simp [polynomialGates, expression, compilation]
  have hRange : ∀ gate ∈ polynomialGates polynomialCode,
      gate.InRange compilation.nextSlot := by
    intro gate hGate
    simp only [polynomialGates, expression, compilation, List.mem_append,
      List.mem_singleton] at hGate
    rcases hGate with hGate | rfl
    · exact ArithmeticExpression.compile_gates_inRange hSources gate hGate
    · simpa [StraightLineGate.InRange] using hOutput
  rw [polynomialInstance, show
      (let expression := ArithmeticExpression.polynomial polynomialCode.terms
       let compilation := ArithmeticExpression.compile expression polynomialCode.arity
       blockInstance compilation.nextSlot (polynomialGates polynomialCode)) =
        blockInstance compilation.nextSlot (polynomialGates polynomialCode) by rfl]
  rw [straightLineInstance_correct hPositive hGates hRange]
  constructor
  · rintro ⟨assignment, hLength, hBlock⟩
    have hSplit := (blockHolds_append assignment compilation.gates
      [.const compilation.outputSlot 0]).1 (by
        simpa [polynomialGates, expression, compilation] using hBlock)
    have hZero : assignment.getD compilation.outputSlot 0 = 0 := by
      simpa [blockHolds, StraightLineGate.holds] using hSplit.2
    have hComputed : assignment.getD compilation.outputSlot 0 = expression.eval assignment :=
      ArithmeticExpression.compile_correct hSources assignment hSplit.1
    refine ⟨assignment, ?_⟩
    rw [← ArithmeticExpression.eval_polynomial]
    exact hComputed.symm.trans hZero
  · rintro ⟨sourceAssignment, hRoot⟩
    obtain ⟨normalizedAssignment, hNormalizedLength, hNormalizedRoot⟩ :=
      Hilbert10.PolynomialCode.exists_length_eq_arity_evalInt_eq
        polynomialCode sourceAssignment
    let fullAssignment :=
      ArithmeticExpression.realize expression polynomialCode.arity normalizedAssignment
    have hFullLength : fullAssignment.length = compilation.nextSlot :=
      ArithmeticExpression.length_realize hNormalizedLength
    have hCore : blockHolds fullAssignment compilation.gates :=
      ArithmeticExpression.blockHolds_realize hSources hNormalizedLength
    obtain ⟨extension, hExtension⟩ :=
      ArithmeticExpression.exists_eq_append_realize expression polynomialCode.arity
        normalizedAssignment
    have hExpressionStable : expression.eval fullAssignment = expression.eval normalizedAssignment := by
      unfold fullAssignment
      rw [hExtension]
      exact ArithmeticExpression.eval_append hSources (by omega)
    have hComputed : fullAssignment.getD compilation.outputSlot 0 = expression.eval fullAssignment :=
      ArithmeticExpression.compile_correct hSources fullAssignment hCore
    have hOutputZero : fullAssignment.getD compilation.outputSlot 0 = 0 := by
      rw [hComputed, hExpressionStable, ArithmeticExpression.eval_polynomial,
        hNormalizedRoot, hRoot]
    refine ⟨fullAssignment, hFullLength, ?_⟩
    apply (blockHolds_append _ _ _).2
    exact ⟨hCore, by simpa [blockHolds, StraightLineGate.holds] using hOutputZero⟩

/-- The two quadratic inequalities fixing source slot `0` to a natural
input, written directly so only their constant coefficients vary. -/
def inputConstraints (input : ℕ) : List Constraint :=
  [Constraint.ofData (-(input : ℤ)) [LinearTerm.ofData 0 1] [],
    Constraint.ofData (input : ℤ) [LinearTerm.ofData 0 (-1)] []]

/-- Attach the varying input equation to a fixed tail of constraints. -/
def fixedInputInstance (variableCount : ℕ) (fixedConstraints : List Constraint)
    (input : ℕ) : Code :=
  Code.ofData variableCount (inputConstraints input ++ fixedConstraints)

/-- The direct input constraints are exactly the compilation of the
constant gate fixing slot `0`. -/
lemma inputConstraints_eq_compile (input : ℕ) :
    inputConstraints input = (StraightLineGate.const 0 (input : ℤ)).compile := by
  simp [inputConstraints, StraightLineGate.compile, StraightLineGate.baseConstraint,
    Constraint.asEquation, Constraint.negate, Constraint.ofData, LinearTerm.ofData,
    LinearTerm.negate]

/-- Specializing the single input constant of a fixed quadratic template is computable. -/
lemma computable_fixedInputInstance (variableCount : ℕ) (fixedConstraints : List Constraint) :
    @Computable ℕ Code inferInstance Code.primcodable
      (fixedInputInstance variableCount fixedConstraints) := by
  let linearListCoding := @Primcodable.list LinearTerm LinearTerm.primcodable
  let quadraticListCoding := @Primcodable.list QuadraticTerm QuadraticTerm.primcodable
  let termListsCoding := @Primcodable.prod _ _ linearListCoding quadraticListCoding
  let constraintDataCoding := @Primcodable.prod ℤ _ inferInstance termListsCoding
  let constraintListCoding := @Primcodable.list Constraint Constraint.primcodable
  let codeDataCoding := @Primcodable.prod ℕ _ inferInstance constraintListCoding
  have hFirst : @Primrec ℕ Constraint inferInstance Constraint.primcodable fun input ↦
      Constraint.ofData (-(input : ℤ)) [LinearTerm.ofData 0 1] [] := by
    have hTerms := @Primrec.pair ℕ _ _ inferInstance linearListCoding quadraticListCoding _ _
      (@Primrec.const ℕ _ inferInstance linearListCoding [LinearTerm.ofData 0 1])
      (@Primrec.const ℕ _ inferInstance quadraticListCoding [])
    have hData := @Primrec.pair ℕ ℤ _ inferInstance inferInstance termListsCoding _ _
      (Primrec.int_neg.comp Primrec.int_natCast) hTerms
    have hBuild := @Primrec.comp ℕ _ Constraint inferInstance constraintDataCoding
      Constraint.primcodable _ _ Constraint.primrec_ofData hData
    exact @Primrec.of_eq ℕ Constraint inferInstance Constraint.primcodable _ _
      hBuild (fun _ ↦ rfl)
  have hSecond : @Primrec ℕ Constraint inferInstance Constraint.primcodable fun input ↦
      Constraint.ofData (input : ℤ) [LinearTerm.ofData 0 (-1)] [] := by
    have hTerms := @Primrec.pair ℕ _ _ inferInstance linearListCoding quadraticListCoding _ _
      (@Primrec.const ℕ _ inferInstance linearListCoding [LinearTerm.ofData 0 (-1)])
      (@Primrec.const ℕ _ inferInstance quadraticListCoding [])
    have hData := @Primrec.pair ℕ ℤ _ inferInstance inferInstance termListsCoding _ _
      Primrec.int_natCast hTerms
    have hBuild := @Primrec.comp ℕ _ Constraint inferInstance constraintDataCoding
      Constraint.primcodable _ _ Constraint.primrec_ofData hData
    exact @Primrec.of_eq ℕ Constraint inferInstance Constraint.primcodable _ _
      hBuild (fun _ ↦ rfl)
  have hInputConstraints : @Primrec ℕ (List Constraint) inferInstance constraintListCoding
      inputConstraints := by
    have hTail := @Primrec₂.comp ℕ Constraint (List Constraint) (List Constraint)
      inferInstance Constraint.primcodable constraintListCoding constraintListCoding _ _ _
      (@Primrec.list_cons Constraint Constraint.primcodable) hSecond
      (@Primrec.const ℕ _ inferInstance constraintListCoding [])
    have hList := @Primrec₂.comp ℕ Constraint (List Constraint) (List Constraint)
      inferInstance Constraint.primcodable constraintListCoding constraintListCoding _ _ _
      (@Primrec.list_cons Constraint Constraint.primcodable) hFirst hTail
    exact @Primrec.of_eq ℕ (List Constraint) inferInstance constraintListCoding _ _
      hList (fun _ ↦ rfl)
  have hConstraints := @Primrec₂.comp ℕ (List Constraint) (List Constraint) (List Constraint)
    inferInstance constraintListCoding constraintListCoding constraintListCoding _ _ _
    (@Primrec.list_append Constraint Constraint.primcodable) hInputConstraints
    (@Primrec.const ℕ _ inferInstance constraintListCoding fixedConstraints)
  have hCode := @Primrec.comp ℕ _ Code inferInstance codeDataCoding Code.primcodable _ _
    Code.primrec_ofData
    (@Primrec.pair ℕ ℕ (List Constraint) inferInstance inferInstance constraintListCoding _ _
      (Primrec.const variableCount) hConstraints)
  exact @Primrec.to_comp ℕ Code inferInstance Code.primcodable _ hCode

/-- A fixed natural polynomial template, with all source slots guarded
as nonnegative and slot `0` fixed to the varying input. -/
def naturalPolynomialInstance (polynomialCode : Hilbert10.PolynomialCode)
    (sourceCount input : ℕ) : Code :=
  let expression := ArithmeticExpression.polynomial polynomialCode.terms
  let compilation := ArithmeticExpression.compile expression sourceCount
  let fixedGates :=
    (List.range sourceCount).map StraightLineGate.nonneg ++ compilation.gates ++
      [.const compilation.outputSlot 0]
  fixedInputInstance compilation.nextSlot (compileBlock fixedGates) input

/-- Specializing the input of a fixed natural-polynomial gate template is
computable. -/
lemma computable_naturalPolynomialInstance (polynomialCode : Hilbert10.PolynomialCode)
    (sourceCount : ℕ) :
    @Computable ℕ Code inferInstance Code.primcodable
      (naturalPolynomialInstance polynomialCode sourceCount) := by
  exact computable_fixedInputInstance _ _

/-- The natural-polynomial instance is the corresponding straight-line
block with its input gate prepended. -/
lemma naturalPolynomialInstance_eq_blockInstance (polynomialCode : Hilbert10.PolynomialCode)
    (sourceCount input : ℕ) :
    naturalPolynomialInstance polynomialCode sourceCount input =
      let expression := ArithmeticExpression.polynomial polynomialCode.terms
      let compilation := ArithmeticExpression.compile expression sourceCount
      blockInstance compilation.nextSlot
        (.const 0 (input : ℤ) ::
          (List.range sourceCount).map StraightLineGate.nonneg ++ compilation.gates ++
            [.const compilation.outputSlot 0]) := by
  rw [naturalPolynomialInstance]
  simp only [fixedInputInstance, blockInstance, compileBlock, inputConstraints_eq_compile]
  congr 1

/-- Casting `Int.toNat` back to integers recovers a finite prefix whose
entries are all nonnegative. -/
lemma map_natCast_toNat_take {assignment : List ℤ} {count : ℕ}
    (hCount : count ≤ assignment.length)
    (hNonneg : ∀ index < count, 0 ≤ assignment.getD index 0) :
    (assignment.take count).map (fun value ↦ ((value.toNat : ℕ) : ℤ)) =
      assignment.take count := by
  refine List.ext_getElem (by simp) fun index hMap hTake ↦ ?_
  have hIndex : index < count := by
    exact lt_of_lt_of_le hTake (by simp)
  have hAssignmentIndex : index < assignment.length := lt_of_lt_of_le hIndex hCount
  have hValue := hNonneg index hIndex
  have hGetD : assignment.getD index 0 = assignment[index]'hAssignmentIndex := by
    exact List.getD_eq_getElem assignment 0 hAssignmentIndex
  simp only [List.getElem_map, List.getElem_take]
  rw [hGetD] at hValue
  omega

/-- The fixed natural-polynomial template is solvable exactly when the
polynomial has a natural root of the chosen source length whose first coordinate is the input. -/
lemma naturalPolynomialInstance_correct (polynomialCode : Hilbert10.PolynomialCode)
    (sourceCount input : ℕ) (hSourceCount : 0 < sourceCount)
    (hArity : polynomialCode.arity ≤ sourceCount) :
    hasSolution (naturalPolynomialInstance polynomialCode sourceCount input) ↔
      ∃ values : List ℕ,
        values.length = sourceCount ∧ values.getD 0 0 = input ∧ polynomialCode.eval values = 0 := by
  let expression := ArithmeticExpression.polynomial polynomialCode.terms
  let compilation := ArithmeticExpression.compile expression sourceCount
  let nonnegGates := (List.range sourceCount).map StraightLineGate.nonneg
  let gates :=
    .const 0 (input : ℤ) :: nonnegGates ++ compilation.gates ++
      [.const compilation.outputSlot 0]
  have hSources : expression.SourcesBelow sourceCount :=
    ArithmeticExpression.sourcesBelow_mono hArity (polynomial_sourcesBelow polynomialCode)
  have hNext : sourceCount ≤ compilation.nextSlot :=
    ArithmeticExpression.le_compile_nextSlot expression sourceCount
  have hOutput : compilation.outputSlot < compilation.nextSlot :=
    ArithmeticExpression.compile_outputSlot_lt hSources
  have hPositive : 0 < compilation.nextSlot := lt_of_lt_of_le hSourceCount hNext
  have hGates : gates ≠ [] := by
    simp [gates]
  have hRange : ∀ gate ∈ gates, gate.InRange compilation.nextSlot := by
    intro gate hGate
    change gate ∈
      (.const 0 (input : ℤ) ::
        nonnegGates ++ compilation.gates ++ [.const compilation.outputSlot 0]) at hGate
    rcases List.mem_cons.1 hGate with hHead | hGate
    · subst gate
      simpa [StraightLineGate.InRange] using lt_of_lt_of_le hSourceCount hNext
    · have hTail := (List.mem_append.1 hGate)
      rcases hTail with hNonnegOrCore | hOutputGate
      · rcases List.mem_append.1 hNonnegOrCore with hNonneg | hCore
        · obtain ⟨index, hIndex, rfl⟩ := List.mem_map.1 hNonneg
          simp only [StraightLineGate.InRange]
          exact lt_of_lt_of_le (List.mem_range.1 hIndex) hNext
        · exact ArithmeticExpression.compile_gates_inRange hSources gate hCore
      · simp only [List.mem_singleton] at hOutputGate
        subst hOutputGate
        simpa [StraightLineGate.InRange] using hOutput
  rw [naturalPolynomialInstance_eq_blockInstance]
  change hasSolution (blockInstance compilation.nextSlot gates) ↔ _
  rw [straightLineInstance_correct hPositive hGates hRange]
  constructor
  · rintro ⟨assignment, hLength, hBlock⟩
    have hInputAndTail :
        (StraightLineGate.const 0 (input : ℤ)).holds assignment ∧
          blockHolds assignment
            (nonnegGates ++ compilation.gates ++ [.const compilation.outputSlot 0]) := by
      simpa [gates, blockHolds] using hBlock
    have hTail := (blockHolds_append assignment
      (nonnegGates ++ compilation.gates) [.const compilation.outputSlot 0]).1
        hInputAndTail.2
    have hNonnegAndCore :=
      (blockHolds_append assignment nonnegGates compilation.gates).1 hTail.1
    have hInputInteger : assignment.getD 0 0 = (input : ℤ) := by
      simpa [StraightLineGate.holds] using hInputAndTail.1
    have hNonneg : ∀ index < sourceCount, 0 ≤ assignment.getD index 0 := by
      intro index hIndex
      exact (blockHolds_map_nonneg assignment (List.range sourceCount)).1 hNonnegAndCore.1
        index (List.mem_range.2 hIndex)
    have hOutputZero : assignment.getD compilation.outputSlot 0 = 0 := by
      simpa [blockHolds, StraightLineGate.holds] using hTail.2
    have hExpressionZero : expression.eval assignment = 0 := by
      rw [← ArithmeticExpression.compile_correct hSources assignment hNonnegAndCore.2]
      exact hOutputZero
    let values := (assignment.take sourceCount).map Int.toNat
    have hValuesLength : values.length = sourceCount := by
      simp only [values, List.length_map, List.length_take, hLength]
      omega
    have hCast : values.map (Nat.cast : ℕ → ℤ) = assignment.take sourceCount := by
      unfold values
      rw [List.map_map]
      exact map_natCast_toNat_take (assignment := assignment) (by omega) hNonneg
    have hTakeEval : polynomialCode.evalInt (assignment.take sourceCount) = 0 := by
      have hSplit := polynomialCode.evalInt_append_of_arity_le
        (x := assignment.take sourceCount) (y := assignment.drop sourceCount) (by
          simp only [List.length_take, hLength]
          omega)
      rw [List.take_append_drop] at hSplit
      rw [← hSplit, ← ArithmeticExpression.eval_polynomial]
      exact hExpressionZero
    have hNaturalEval : polynomialCode.eval values = 0 := by
      calc
        polynomialCode.eval values =
            polynomialCode.evalInt (values.map (Nat.cast : ℕ → ℤ)) :=
          (Hilbert10.PolynomialCode.evalInt_map_natCast polynomialCode values).symm
        _ = polynomialCode.evalInt (assignment.take sourceCount) := by
          simpa using congrArg polynomialCode.evalInt hCast
        _ = 0 := hTakeEval
    have hInputNatural : values.getD 0 0 = input := by
      have hTakeGetD : (assignment.take sourceCount).getD 0 0 = assignment.getD 0 0 := by
        have hTakePositive : 0 < (assignment.take sourceCount).length := by
          simp only [List.length_take, hLength]
          omega
        have hAppend := List.getD_append (assignment.take sourceCount)
          (assignment.drop sourceCount) 0 0 hTakePositive
        rw [List.take_append_drop] at hAppend
        exact hAppend.symm
      unfold values
      have hMap :
          ((assignment.take sourceCount).map Int.toNat).getD 0 0 =
            Int.toNat ((assignment.take sourceCount).getD 0 0) := by
        simpa using List.getD_map (assignment.take sourceCount) (0 : ℤ) Int.toNat
      rw [hMap, hTakeGetD, hInputInteger]
      omega
    exact ⟨values, hValuesLength, hInputNatural, hNaturalEval⟩
  · rintro ⟨values, hValuesLength, hInputNatural, hNaturalRoot⟩
    let sourceAssignment := values.map (Nat.cast : ℕ → ℤ)
    let assignment := ArithmeticExpression.realize expression sourceCount sourceAssignment
    have hSourceLength : sourceAssignment.length = sourceCount := by
      simpa [sourceAssignment] using hValuesLength
    have hLength : assignment.length = compilation.nextSlot :=
      ArithmeticExpression.length_realize hSourceLength
    have hCore : blockHolds assignment compilation.gates :=
      ArithmeticExpression.blockHolds_realize hSources hSourceLength
    obtain ⟨extension, hExtension⟩ :=
      ArithmeticExpression.exists_eq_append_realize expression sourceCount sourceAssignment
    have hExpressionStable : expression.eval assignment = expression.eval sourceAssignment := by
      unfold assignment
      rw [hExtension]
      exact ArithmeticExpression.eval_append hSources (by omega)
    have hOutputZero : assignment.getD compilation.outputSlot 0 = 0 := by
      rw [ArithmeticExpression.compile_correct hSources assignment hCore,
        hExpressionStable, ArithmeticExpression.eval_polynomial]
      change polynomialCode.evalInt sourceAssignment = 0
      unfold sourceAssignment
      rw [Hilbert10.PolynomialCode.evalInt_map_natCast, hNaturalRoot]
    have hInputInteger : assignment.getD 0 0 = (input : ℤ) := by
      unfold assignment
      rw [hExtension, List.getD_append]
      · have hMap : sourceAssignment.getD 0 0 = (values.getD 0 0 : ℤ) := by
          unfold sourceAssignment
          simpa using List.getD_map values 0 (Nat.cast : ℕ → ℤ)
        rw [hMap, hInputNatural]
      · simpa [sourceAssignment, hValuesLength] using hSourceCount
    have hNonneg : blockHolds assignment nonnegGates := by
      apply (blockHolds_map_nonneg assignment (List.range sourceCount)).2
      intro index hIndex
      unfold assignment
      rw [hExtension, List.getD_append]
      · have hMap : sourceAssignment.getD index 0 = (values.getD index 0 : ℤ) := by
          unfold sourceAssignment
          simpa using List.getD_map values 0 (Nat.cast : ℕ → ℤ)
        rw [hMap]
        exact Int.natCast_nonneg _
      · simpa [sourceAssignment, hValuesLength] using List.mem_range.1 hIndex
    refine ⟨assignment, hLength, ?_⟩
    simp only [gates, blockHolds]
    constructor
    · exact hInputInteger
    · apply (blockHolds_append _ _ _).2
      constructor
      · exact (blockHolds_append _ _ _).2 ⟨hNonneg, hCore⟩
      · simpa [blockHolds, StraightLineGate.holds] using hOutputZero

end QuadraticIntegerFeasibility
