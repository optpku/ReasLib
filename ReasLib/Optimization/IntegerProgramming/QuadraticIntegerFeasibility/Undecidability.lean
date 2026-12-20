/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.QuadraticIntegerFeasibility.Polynomial
public import Mathlib.Computability.Reduce
import ReasLib.Computability.REPred
import ReasLib.NumberTheory.Hilbert10.DPRM
import ReasLib.NumberTheory.Hilbert10.NormalForm
import ReasLib.NumberTheory.Hilbert10.PolynomialCodeRepresents
import Mathlib.Computability.Halting

/-!
# Undecidability of quadratic integer feasibility

There is no computable decision procedure for integer solvability of finite
nonempty systems of quadratic inequalities with integer coefficients. The
Davis–Putnam–Robinson–Matiyasevich theorem represents halting at input zero by
a fixed Diophantine polynomial. Encoding a program as the input of that
polynomial gives a computable many-one reduction to quadratic feasibility.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.3.3.
-/

public section

namespace QuadraticIntegerFeasibility

/-- The halting predicate at input zero many-one reduces to solvability of coded quadratic
integer inequalities. -/
private lemma haltingManyOneToHasSolution :
    @ManyOneReducible Nat.Partrec.Code Code inferInstance Code.primcodable
      (fun c ↦ (Nat.Partrec.Code.eval c 0).Dom) hasSolution := by
  -- Represent the encoded halting predicate by a fixed natural polynomial.
  let R : ℕ → Prop := fun code ↦
    (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code code) 0).Dom
  have hEncoded : REPred R := by
    exact Partrec.comp (ComputablePred.halting_problem_re 0)
      (Computable.ofNat Nat.Partrec.Code)
  have hDioph : Dioph {values : Fin 1 → ℕ | R (values 0)} :=
    Hilbert10.REPred.dioph (Hilbert10.REPred.fin_one hEncoded)
  obtain ⟨witnessCount, polynomial, hRepresents⟩ :=
    (Hilbert10.dioph_iff_exists_fin_mvPolynomial _).mp hDioph
  obtain ⟨polynomialCode, hArity, hPolynomialCode⟩ :=
    Hilbert10.PolynomialCode.exists_code_representsNat hRepresents
  -- Convert the finite input/witness tuples from the representation theorem to the single list
  -- interface consumed by the quadratic compiler.
  have hListRepresentation (input : ℕ) :
      R input ↔ ∃ values : List ℕ,
        values.length = 1 + witnessCount ∧ values.getD 0 0 = input ∧
          polynomialCode.eval values = 0 := by
    constructor
    · intro hInput
      have hConstantInput : R ((fun _ : Fin 1 ↦ input) 0) := by
        simpa using hInput
      obtain ⟨witnesses, hRoot⟩ :=
        (hPolynomialCode (fun _ : Fin 1 ↦ input)).1 hConstantInput
      refine ⟨List.ofFn (fun _ : Fin 1 ↦ input) ++ List.ofFn witnesses, ?_, ?_, hRoot⟩
      · simp only [List.length_append, List.length_ofFn]
      · simp
    · rintro ⟨values, hLength, hInput, hRoot⟩
      cases values with
      | nil =>
          simp only [List.length_nil] at hLength
          omega
      | cons head tail =>
          have hTailLength : tail.length = witnessCount := by
            simp only [List.length_cons] at hLength
            omega
          have hHead : head = input := by
            simpa using hInput
          subst head
          have hTailOfFn :
              List.ofFn (fun index : Fin witnessCount ↦ tail.getD index 0) = tail :=
            Hilbert10.PolynomialCode.ofFn_getD_of_length_eq hTailLength
          have hConstantInput : R ((fun _ : Fin 1 ↦ input) 0) := by
            apply (hPolynomialCode (fun _ : Fin 1 ↦ input)).2
            refine ⟨fun index ↦ tail.getD index 0, ?_⟩
            rw [hTailOfFn]
            simpa using hRoot
          simpa using hConstantInput
  -- The polynomial and its compiled gate block are fixed; the program code changes only the
  -- computable input constant in slot zero.
  have hSourcePositive : 0 < 1 + witnessCount := by
    omega
  refine ⟨fun code ↦ naturalPolynomialInstance polynomialCode (1 + witnessCount)
      (Encodable.encode code),
    @Computable.comp Nat.Partrec.Code ℕ Code inferInstance inferInstance Code.primcodable _ _
      (computable_naturalPolynomialInstance polynomialCode (1 + witnessCount)) Computable.encode,
    fun code ↦ ?_⟩
  calc
    (Nat.Partrec.Code.eval code 0).Dom ↔ R (Encodable.encode code) := by
      simp [R]
    _ ↔ ∃ values : List ℕ,
        values.length = 1 + witnessCount ∧ values.getD 0 0 = Encodable.encode code ∧
          polynomialCode.eval values = 0 := hListRepresentation (Encodable.encode code)
    _ ↔ hasSolution
        (naturalPolynomialInstance polynomialCode (1 + witnessCount) (Encodable.encode code)) :=
      (naturalPolynomialInstance_correct polynomialCode (1 + witnessCount)
        (Encodable.encode code)
        hSourcePositive hArity).symm

/-- The canonical decision problem asking whether a finite nonempty system
of quadratic inequalities with integer coefficients has an integer solution is undecidable. -/
theorem undecidable :
    ¬ @Computable Code Bool Code.primcodable inferInstance decisionProblem.answer := by
  -- First package the Boolean output as a computable decidable predicate.
  intro hDecision
  have hAnswerTrue : @ComputablePred Code Code.primcodable
      (fun code ↦ decisionProblem.answer code = true) := by
    exact (@ComputablePred.computable_iff Code Code.primcodable
      (fun code ↦ decisionProblem.answer code = true)).2 ⟨decisionProblem.answer, hDecision, rfl⟩
  -- Then transport that computable predicate along the problem specification.
  have hHasSolution : @ComputablePred Code Code.primcodable hasSolution :=
    @ComputablePred.of_eq Code Code.primcodable _ _ hAnswerTrue decisionProblem_answer_eq_true_iff
  -- Pull computability back along the halting-to-feasibility reduction.
  have hHalting :
      ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) :=
    @ComputablePred.computable_of_manyOneReducible Nat.Partrec.Code Code inferInstance
      Code.primcodable _ _ haltingManyOneToHasSolution hHasSolution
  -- This contradicts the standard undecidability of the halting problem.
  exact ComputablePred.halting_problem 0 hHalting

/-- Computability of the canonical Boolean answer function is equivalent to computability of the
solvability predicate `hasSolution`. -/
theorem computable_answer_iff_computablePred_hasSolution :
    @Computable Code Bool Code.primcodable inferInstance decisionProblem.answer ↔
      @ComputablePred Code Code.primcodable hasSolution := by
  unfold decisionProblem DecisionProblem.ofYesSet
  exact (@computablePred_iff_computable_decide Code Code.primcodable hasSolution
    (Classical.decPred { code : Code | hasSolution code })).symm

/-- Solvability of coded systems of quadratic integer inequalities is undecidable. -/
theorem hasSolution_not_computable :
    ¬ @ComputablePred Code Code.primcodable hasSolution := by
  simpa [computable_answer_iff_computablePred_hasSolution] using undecidable

/-- A computable Boolean decider for solvable coded systems is equivalent to computability of the
solvability predicate `hasSolution`. -/
theorem computablePred_iff_exists_computableDecider :
    @ComputablePred Code Code.primcodable hasSolution ↔
      ∃ decider : Code → Bool,
        @Computable Code Bool Code.primcodable inferInstance decider ∧
          ∀ code, hasSolution code ↔ decider code = true := by
  constructor
  · intro hComputable
    rcases (@ComputablePred.computable_iff Code Code.primcodable hasSolution).mp hComputable with
      ⟨decider, hDecider, hSpec⟩
    refine ⟨decider, hDecider, ?_⟩
    intro code
    have hCode : hasSolution code = (decider code : Prop) := congrFun hSpec code
    rw [hCode]
  · rintro ⟨decider, hDecider, hSpec⟩
    refine (@ComputablePred.computable_iff Code Code.primcodable hasSolution).mpr ?_
    refine ⟨decider, hDecider, ?_⟩
    funext code
    apply propext
    simpa using hSpec code

/-- No computable Boolean decider recognizes exactly the solvable coded systems of quadratic
integer inequalities. -/
theorem noComputableDecider :
    ¬ ∃ decider : Code → Bool,
        @Computable Code Bool Code.primcodable inferInstance decider ∧
          ∀ code, hasSolution code ↔ decider code = true := by
  simpa [computablePred_iff_exists_computableDecider] using hasSolution_not_computable

end QuadraticIntegerFeasibility
