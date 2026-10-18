import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_14
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a504103dcf596226665096a7



-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open scoped BigOperators

noncomputable section

/- Proposition 4.14 is `source-facing` in the Chapter 4 conjugacy API. The `core/canonical`
owner abstraction is `conjugate_function` from Definition 4.1, and the relevant `bridge/view`
owner is `conjugate_function_separable_sum_eq_sum_conjugate_function` from Theorem 4.3. The only
primitive local data are the scalar and coordinatewise negative-entropy integrands; the scalar and
Euclidean primal conjugacy formulas are derived from the chapter owner notation `f∗` rather than
stored as parallel dual-space wrappers. -/

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

recall conjugate_function_primal_apply

/-  The scalar negative-entropy integrand `t ↦ t log t` on `[0, ∞)`, extended by `∞` on the
negative ray. -/

def recovered_0 : ℝ → EReal :=
  fun t ↦ if 0 ≤ t then ((t * Real.log t : ℝ) : EReal) else ⊤

/-  On the nonnegative ray, `negative_entropy_scalar` is the finite value `t log t`. -/

example : @recovered_0 = @_root_.negative_entropy_scalar := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {t : ℝ} (ht : 0 ≤ t) :
    negative_entropy_scalar t = ((t * Real.log t : ℝ) : EReal) := by
  first
  | exact _root_.negative_entropy_scalar_of_nonneg
  | exact _root_.negative_entropy_scalar_of_nonneg (t := t) (ht := ht)
  | solve | apply _root_.negative_entropy_scalar_of_nonneg <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 {t : ℝ} (ht : t < 0) :
    negative_entropy_scalar t = ⊤ := by
  first
  | exact _root_.negative_entropy_scalar_of_neg
  | exact _root_.negative_entropy_scalar_of_neg (t := t) (ht := ht)
  | solve | apply _root_.negative_entropy_scalar_of_neg <;> assumption

#print axioms recovered_2

def recovered_3 (n : ℕ) : EuclideanSpace ℝ (Fin n) → EReal :=
  fun x ↦ ∑ i : Fin n, negative_entropy_scalar (x i)

/-  Evaluating `negative_entropy_function n` at `x` sums the scalar negative-entropy integrand over
the coordinates. -/

example : @recovered_3 = @_root_.negative_entropy_function := rfl
#print axioms recovered_3

@[simp] theorem recovered_4 (x : E) :
    negative_entropy_function n x = ∑ i, negative_entropy_scalar (x i) := by
  first
  | exact _root_.negative_entropy_function_apply
  | exact _root_.negative_entropy_function_apply (x := x)
  | solve | apply _root_.negative_entropy_function_apply <;> assumption

#print axioms recovered_4

lemma recovered_5 : IsProperExtendedRealFunction negative_entropy_scalar := by
  first
  | exact _root_.negativeEntropyScalar_isProper
  | solve | apply _root_.negativeEntropyScalar_isProper <;> assumption

#print axioms recovered_5

lemma recovered_6 {s t : ℝ} (ht : 0 ≤ t) :
    s * t - t * Real.log t ≤ Real.exp (s - 1) := by
  first
  | exact _root_.negativeEntropyObjective_le_expShift
  | exact _root_.negativeEntropyObjective_le_expShift (s := s) (t := t) (ht := ht)
  | solve | apply _root_.negativeEntropyObjective_le_expShift <;> assumption

#print axioms recovered_6

lemma recovered_7 (s : ℝ) :
    s * Real.exp (s - 1) - Real.exp (s - 1) * Real.log (Real.exp (s - 1)) =
      Real.exp (s - 1) := by
  first
  | exact _root_.negativeEntropyObjective_eq_expShift_atExp
  | exact _root_.negativeEntropyObjective_eq_expShift_atExp (s := s)
  | solve | apply _root_.negativeEntropyObjective_eq_expShift_atExp <;> assumption

#print axioms recovered_7

lemma recovered_8 (s t : ℝ) :
    ((InnerProductSpace.toDualMap ℝ ℝ) s) t = s * t := by
  first
  | exact _root_.realToDualMap_apply_eq_mul
  | exact _root_.realToDualMap_apply_eq_mul (s := s) (t := t)
  | solve | apply _root_.realToDualMap_apply_eq_mul <;> assumption

#print axioms recovered_8

lemma recovered_9 (s : ℝ) :
    IsGreatest
      (Set.range
        (fun t : ℝ ↦ ((((InnerProductSpace.toDualMap ℝ ℝ) s) t : ℝ) : EReal) -
          negative_entropy_scalar t))
      (((Real.exp (s - 1) : ℝ) : EReal)) := by
  first
  | exact _root_.negativeEntropyScalarObjectiveEReal_isGreatest
  | exact _root_.negativeEntropyScalarObjectiveEReal_isGreatest (s := s)
  | solve | apply _root_.negativeEntropyScalarObjectiveEReal_isGreatest <;> assumption

#print axioms recovered_9

theorem recovered_10 (s : ℝ) :
    (negative_entropy_scalar∗) s = ((Real.exp (s - 1) : ℝ) : EReal) := by
  first
  | exact _root_.negative_entropy_scalar_conjugate_eq
  | exact _root_.negative_entropy_scalar_conjugate_eq (s := s)
  | solve | apply _root_.negative_entropy_scalar_conjugate_eq <;> assumption

#print axioms recovered_10

theorem recovered_11
    (y : E) :
    ((negative_entropy_function n)∗) y = ∑ i, (negative_entropy_scalar∗) (y i) := by
  first
  | exact _root_.negative_entropy_function_conjugate_eq_sum_scalar_conjugates
  | exact _root_.negative_entropy_function_conjugate_eq_sum_scalar_conjugates (y := y)
  | solve | apply _root_.negative_entropy_function_conjugate_eq_sum_scalar_conjugates <;> assumption

#print axioms recovered_11

theorem recovered_12
    (y : E) :
    ((negative_entropy_function n)∗) y = ∑ i, ((Real.exp (y i - 1) : ℝ) : EReal) := by
  first
  | exact _root_.negative_entropy_function_conjugate_eq_sum_exp
  | exact _root_.negative_entropy_function_conjugate_eq_sum_exp (y := y)
  | solve | apply _root_.negative_entropy_function_conjugate_eq_sum_exp <;> assumption

#print axioms recovered_12
end

end



end Recovery_F_a504103dcf596226665096a7
