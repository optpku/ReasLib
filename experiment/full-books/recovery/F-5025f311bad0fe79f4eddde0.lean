import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5025f311bad0fe79f4eddde0

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open scoped BigOperators

noncomputable section

/- Proposition 4.16 is `source-facing`: its primitive data are the simplex-constrained negative
entropy and the associated finite Fenchel objective, while the canonical softmax owner declaration
is already `softmax_point` from Proposition 3.35. The Chapter 4 `core/canonical` owner
abstraction for Fenchel conjugates is `conjugate_function` from Definition 4.1, so this file
reuses both upstream owners directly instead of keeping parallel local copies. -/

section

variable {n : ℕ}

/- Classical decidability for membership in the standard simplex, used to define the extended
negative entropy by cases. -/

local instance recovered_0 :
    DecidablePred (fun x : Fin n → ℝ ↦ x ∈ stdSimplex ℝ (Fin n)) :=
  Classical.decPred _

/-  The negative entropy on the standard simplex, extended by `∞` outside `stdSimplex ℝ (Fin n)`.
This is the function `x ↦ ∑ i, x i * log (x i)` from the source proposition. -/

example : @recovered_0 = @_root_.stdSimplex_mem_decidable := rfl
#print axioms recovered_0

def recovered_1 (n : ℕ) : (Fin n → ℝ) → EReal :=
  fun x ↦
    if x ∈ stdSimplex ℝ (Fin n) then
      ((∑ i, x i * Real.log (x i) : ℝ) : EReal)
    else
      ⊤

/-  On simplex points, `negative_entropy_on_stdSimplex` is the finite negative-entropy sum. -/

example : @recovered_1 = @_root_.negative_entropy_on_stdSimplex := rfl
#print axioms recovered_1

@[simp] theorem recovered_2
    {x : Fin n → ℝ} (hx : x ∈ stdSimplex ℝ (Fin n)) :
    negative_entropy_on_stdSimplex n x = ((∑ i, x i * Real.log (x i) : ℝ) : EReal) := by
  first
  | exact _root_.negative_entropy_on_stdSimplex_of_mem
  | exact _root_.negative_entropy_on_stdSimplex_of_mem (x := x) (hx := hx)
  | solve | apply _root_.negative_entropy_on_stdSimplex_of_mem <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    {x : Fin n → ℝ} (hx : x ∉ stdSimplex ℝ (Fin n)) :
    negative_entropy_on_stdSimplex n x = ⊤ := by
  first
  | exact _root_.negative_entropy_on_stdSimplex_of_not_mem
  | exact _root_.negative_entropy_on_stdSimplex_of_not_mem (x := x) (hx := hx)
  | solve | apply _root_.negative_entropy_on_stdSimplex_of_not_mem <;> assumption

#print axioms recovered_3

def recovered_4
    (y x : Fin n → ℝ) : ℝ :=
  -entropy_linear_objective y x

/-  `negative_entropy_fenchel_objective` is the negated Chapter 3 entropy-linear objective. -/

example : @recovered_4 = @_root_.negative_entropy_fenchel_objective := rfl
#print axioms recovered_4

@[simp] theorem recovered_5
    (y x : Fin n → ℝ) :
    negative_entropy_fenchel_objective y x = -entropy_linear_objective y x := by
  first
  | exact _root_.negative_entropy_fenchel_objective_eq_neg_entropy_linear_objective
  | exact _root_.negative_entropy_fenchel_objective_eq_neg_entropy_linear_objective (y := y) (x := x)
  | solve | apply _root_.negative_entropy_fenchel_objective_eq_neg_entropy_linear_objective <;> assumption

#print axioms recovered_5

private theorem recovered_6
    (y : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ stdSimplex ℝ (Fin n)) :
    ((dotProductEquiv ℝ (Fin n) y x : EReal) - negative_entropy_on_stdSimplex n x) =
      ((negative_entropy_fenchel_objective y x : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16.0.negativeEntropyConjugateIntegrand_eq_fenchelObjective_of_mem")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16.0.negativeEntropyConjugateIntegrand_eq_fenchelObjective_of_mem") (y := y) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16.0.negativeEntropyConjugateIntegrand_eq_fenchelObjective_of_mem") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (y : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∉ stdSimplex ℝ (Fin n)) :
    ((dotProductEquiv ℝ (Fin n) y x : EReal) - negative_entropy_on_stdSimplex n x) = ⊥ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16.0.negativeEntropyConjugateIntegrand_eq_bot_of_not_mem")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16.0.negativeEntropyConjugateIntegrand_eq_bot_of_not_mem") (y := y) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16.0.negativeEntropyConjugateIntegrand_eq_bot_of_not_mem") <;> assumption

#print axioms recovered_7

theorem recovered_8
    (y : Fin n → ℝ) :
    conjugate_function (negative_entropy_on_stdSimplex n)
        (dotProductEquiv ℝ (Fin n) y) =
      sSup
        ((fun x : Fin n → ℝ ↦
            ((negative_entropy_fenchel_objective y x : ℝ) : EReal)) ''
          stdSimplex ℝ (Fin n)) := by
  first
  | exact _root_.negative_entropy_on_stdSimplex_conjugate_eq_sSup
  | exact _root_.negative_entropy_on_stdSimplex_conjugate_eq_sSup (y := y)
  | solve | apply _root_.negative_entropy_on_stdSimplex_conjugate_eq_sSup <;> assumption

#print axioms recovered_8

theorem recovered_9
    (y : Fin n → ℝ) :
    IsMaxOn (negative_entropy_fenchel_objective y) (stdSimplex ℝ (Fin n)) (softmax_point y) := by
  first
  | exact _root_.softmax_point_isMaxOn_negative_entropy_fenchel_objective
  | exact _root_.softmax_point_isMaxOn_negative_entropy_fenchel_objective (y := y)
  | solve | apply _root_.softmax_point_isMaxOn_negative_entropy_fenchel_objective <;> assumption

#print axioms recovered_9

theorem recovered_10
    (y : Fin n → ℝ) :
    negative_entropy_fenchel_objective y (softmax_point y) =
      Real.log (∑ j, Real.exp (y j)) := by
  first
  | exact _root_.negative_entropy_fenchel_objective_softmax_eq_log_sum_exp
  | exact _root_.negative_entropy_fenchel_objective_softmax_eq_log_sum_exp (y := y)
  | solve | apply _root_.negative_entropy_fenchel_objective_softmax_eq_log_sum_exp <;> assumption

#print axioms recovered_10
section

variable [NeZero n]

/-  Helper for Proposition 4.16: the simplex image of the finite Fenchel objective attains its
greatest value at the softmax point. -/

private theorem recovered_11
    (y : Fin n → ℝ) :
    IsGreatest
      ((fun x : Fin n → ℝ ↦ ((negative_entropy_fenchel_objective y x : ℝ) : EReal)) ''
        stdSimplex ℝ (Fin n))
      (((negative_entropy_fenchel_objective y (softmax_point y) : ℝ) : EReal)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16.0.negativeEntropyFenchelObjectiveImageIsGreatestAtSoftmax")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16.0.negativeEntropyFenchelObjectiveImageIsGreatestAtSoftmax") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16.0.negativeEntropyFenchelObjectiveImageIsGreatestAtSoftmax") <;> assumption

#print axioms recovered_11

theorem recovered_12
    (y : Fin n → ℝ) :
    conjugate_function (negative_entropy_on_stdSimplex n)
        (dotProductEquiv ℝ (Fin n) y) =
      ((Real.log (∑ j, Real.exp (y j)) : ℝ) : EReal) := by
  first
  | exact _root_.negative_entropy_on_stdSimplex_conjugate_eq_log_sum_exp
  | exact _root_.negative_entropy_on_stdSimplex_conjugate_eq_log_sum_exp (y := y)
  | solve | apply _root_.negative_entropy_on_stdSimplex_conjugate_eq_log_sum_exp <;> assumption

#print axioms recovered_12
end

end


end


end Recovery_F_5025f311bad0fe79f4eddde0
