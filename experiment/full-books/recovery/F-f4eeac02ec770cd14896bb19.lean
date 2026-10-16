import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f4eeac02ec770cd14896bb19



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

/- Proposition 4.10 is `source-facing`: its main content is that the scalar Fenchel objective
`x ↦ x * y - |x|^p / p` attains its maximum. The `core/canonical` owner abstraction for Chapter 4
conjugacy statements is `conjugate_function`, and the reusable scalar-facing `bridge/view` surface
in this chapter is its primal notation `f∗`. There is no additional primitive data here beyond
that source integrand; the conjugacy formula below is derived API for downstream reuse. -/
recall conjugate_function_primal
recall conjugate_function_primal_apply

-- Proof sketch: rewrite the objective as the equality case of Young's inequality for the
-- Hölder-conjugate exponents `p` and `q`. The upper bound comes from `Real.young_inequality`,
-- and equality is attained at `x = sign y * |y| ^ (q - 1)`.
/-  Helper for Proposition 4.10: Young's inequality rearranged into the scalar
Fenchel upper bound. -/

lemma recovered_0 {p q x y : ℝ} (hpq : p.HolderConjugate q) :
    x * y - (|x| ^ p) / p ≤ (|y| ^ q) / q := by
  first
  | exact _root_.powerAbsoluteObjective_le_conjugateValue
  | exact _root_.powerAbsoluteObjective_le_conjugateValue (p := p) (q := q) (x := x) (y := y) (hpq := hpq)
  | solve | apply _root_.powerAbsoluteObjective_le_conjugateValue <;> assumption

#print axioms recovered_0

lemma recovered_1 {p q y : ℝ} (hpq : p.HolderConjugate q) :
    |Real.sign y * |y| ^ (q - 1)| = |y| ^ (q - 1) := by
  first
  | exact _root_.powerAbsoluteSignExtremizerAbs
  | exact _root_.powerAbsoluteSignExtremizerAbs (p := p) (q := q) (y := y) (hpq := hpq)
  | solve | apply _root_.powerAbsoluteSignExtremizerAbs <;> assumption

#print axioms recovered_1

lemma recovered_2 {p q y : ℝ}
    (hpq : p.HolderConjugate q) :
    Real.sign y * |y| ^ (q - 1) * y - (|Real.sign y * |y| ^ (q - 1)| ^ p) / p =
      (|y| ^ q) / q := by
  first
  | exact _root_.powerAbsoluteObjective_eq_conjugateValue_atSignExtremizer
  | exact _root_.powerAbsoluteObjective_eq_conjugateValue_atSignExtremizer (p := p) (q := q) (y := y) (hpq := hpq)
  | solve | apply _root_.powerAbsoluteObjective_eq_conjugateValue_atSignExtremizer <;> assumption

#print axioms recovered_2

lemma recovered_3 {p q y : ℝ} (hpq : p.HolderConjugate q) :
    IsGreatest (Set.range (fun x : ℝ ↦ ((x * y - (|x| ^ p) / p : ℝ) : EReal)))
      (((|y| ^ q) / q : ℝ) : EReal) := by
  first
  | exact _root_.powerAbsoluteObjectiveEReal_isGreatest
  | exact _root_.powerAbsoluteObjectiveEReal_isGreatest (p := p) (q := q) (y := y) (hpq := hpq)
  | solve | apply _root_.powerAbsoluteObjectiveEReal_isGreatest <;> assumption

#print axioms recovered_3

theorem recovered_4 {p q : ℝ} (hpq : p.HolderConjugate q)
    (y : ℝ) :
    IsGreatest (Set.range fun x : ℝ ↦ x * y - (|x| ^ p) / p) ((|y| ^ q) / q) := by
  first
  | exact _root_.power_absolute_function_conjugate_isGreatest
  | exact _root_.power_absolute_function_conjugate_isGreatest (p := p) (q := q) (hpq := hpq) (y := y)
  | solve | apply _root_.power_absolute_function_conjugate_isGreatest <;> assumption

#print axioms recovered_4

theorem recovered_5 {p q : ℝ} (hpq : p.HolderConjugate q) (y : ℝ) :
    ((fun x : ℝ ↦ (((|x| ^ p) / p : ℝ) : EReal))∗) y =
      (((|y| ^ q) / q : ℝ) : EReal) := by
  first
  | exact _root_.power_absolute_function_conjugate_eq
  | exact _root_.power_absolute_function_conjugate_eq (p := p) (q := q) (hpq := hpq) (y := y)
  | solve | apply _root_.power_absolute_function_conjugate_eq <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_f4eeac02ec770cd14896bb19
