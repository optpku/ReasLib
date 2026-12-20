/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

/-!
# Sparse rational Laurent expressions

A Laurent expression is a list of integer exponents paired with rational coefficients.
Terms with the same exponent contribute additively to that coefficient. The module
relates list operations to sums and products of complex evaluations and shows that
expressions supported in a common finite window have equal evaluations whenever their
coefficients agree throughout that window.

On the unit circle, evaluation is continuous and reversing every exponent conjugates
the value. Averaging an expression with its exponent reversal therefore gives the
real part of its value.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate

open scoped BigOperators

/-- A sparse rational Laurent expression. Duplicated exponents are summed,
so algebraic operations can be evaluated and checked without quotient reduction. -/
abbrev Laurent := List (ℤ × ℚ)

/-- Pair the positive and negative frequencies, retaining the exact coefficients. -/
def pairedLaurent (n : ℕ) (c₀ : ℚ) (cp cm : Fin n → ℚ) : Laurent :=
  (0, c₀) :: (List.ofFn (fun i : Fin n ↦
    [((i.val + 1 : ℤ), cp i), (-(i.val + 1 : ℤ), cm i)])).flatten

/-- Evaluate a sparse rational Laurent expression at a complex point by summing its terms. -/
noncomputable def evaluateLaurent (p : Laurent) (z : ℂ) : ℂ :=
  (p.map (fun e ↦ (e.2 : ℂ) * z ^ e.1)).sum

/-- Scale every coefficient by the rational scalar, preserving the exponent and list order. -/
def laurentScale (a : ℚ) (p : Laurent) : Laurent := p.map (fun e ↦ (e.1, a * e.2))

/-- Form all pairwise products by adding exponents and multiplying coefficients, in left-list then right-list order. -/
def laurentMultiply (p q : Laurent) : Laurent :=
  p.flatMap (fun e ↦ q.map (fun f ↦ (e.1 + f.1, e.2 * f.2)))

/-- Reverse the sign of each exponent while preserving coefficients and list order. -/
def laurentStar (p : Laurent) : Laurent := p.map (fun e ↦ (-e.1, e.2))

/-- Append the exponent reversal of a sparse rational Laurent expression to the original
and scale all coefficients by one half. -/
def laurentRealPart (p : Laurent) : Laurent := laurentScale (1 / 2) (p ++ laurentStar p)

/-- The empty Laurent expression evaluates to zero at every complex point. -/
@[simp] theorem evaluateLaurent_nil (z : ℂ) : evaluateLaurent [] z = 0 := rfl

/-- A leading Laurent term contributes its coefficient times the corresponding integer power, added to the tail value. -/
@[simp] theorem evaluateLaurent_cons (e : ℤ × ℚ) (p : Laurent) (z : ℂ) :
    evaluateLaurent (e :: p) z = (e.2 : ℂ) * z ^ e.1 + evaluateLaurent p z := rfl

/-- Every finite rational Laurent expression is continuous on the compact
unit circle, including its zero-frequency point. -/
theorem evaluateLaurent_continuous_circle (p : Laurent) :
    Continuous (fun z : {z : ℂ // ‖z‖ = 1} ↦ evaluateLaurent p z) := by
  induction p with
  | nil => exact continuous_const
  | cons e p ih =>
    simp only [evaluateLaurent_cons]
    apply (continuous_const.mul ?_).add ih
    apply continuous_subtype_val.zpow₀
    intro z
    left
    exact norm_ne_zero_iff.mp (by rw [z.property]; norm_num)

/-- Evaluation of concatenated Laurent expressions is the sum of their evaluations. -/
theorem evaluateLaurent_append (p q : Laurent) (z : ℂ) :
    evaluateLaurent (p ++ q) z = evaluateLaurent p z + evaluateLaurent q z := by
  simp [evaluateLaurent]

/-- Rational coefficient scaling multiplies the complex evaluation by the cast scalar. -/
theorem evaluateLaurent_scale (a : ℚ) (p : Laurent) (z : ℂ) :
    evaluateLaurent (laurentScale a p) z = (a : ℂ) * evaluateLaurent p z := by
  induction p with
  | nil => simp [laurentScale]
  | cons e p ih =>
    change ((a * e.2 : ℚ) : ℂ) * z ^ e.1 + evaluateLaurent (laurentScale a p) z = _
    rw [Rat.cast_mul, ih, evaluateLaurent_cons]
    ring

/-- The pairwise product of Laurent expressions evaluates to the product of their values at any nonzero complex point. -/
theorem evaluateLaurent_multiply (p q : Laurent) {z : ℂ} (hz : z ≠ 0) :
    evaluateLaurent (laurentMultiply p q) z =
      evaluateLaurent p z * evaluateLaurent q z := by
  induction p with
  | nil => simp [laurentMultiply]
  | cons e p ih =>
    change evaluateLaurent ((q.map (fun f ↦ (e.1 + f.1, e.2 * f.2))) ++
      laurentMultiply p q) z = _
    rw [evaluateLaurent_append, ih, evaluateLaurent_cons]
    have h : evaluateLaurent (q.map (fun f ↦ (e.1 + f.1, e.2 * f.2))) z =
        (e.2 : ℂ) * z ^ e.1 * evaluateLaurent q z := by
      simp only [evaluateLaurent, List.map_map]
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro f _
      simp only [Function.comp_apply, Rat.cast_mul, zpow_add₀ hz]
      ring
    rw [h]
    ring

/-- Reversing Laurent exponents evaluates to the complex conjugate of the original value on the unit circle. -/
theorem evaluateLaurent_star (p : Laurent) {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent (laurentStar p) z = star (evaluateLaurent p z) := by
  induction p with
  | nil => simp [laurentStar]
  | cons e p ih =>
    change (e.2 : ℂ) * z ^ (-e.1) + evaluateLaurent (laurentStar p) z = _
    rw [ih, evaluateLaurent_cons, star_add, star_mul]
    simp only [star_zpow₀, Complex.star_def, ← Complex.inv_eq_conj hz,
      inv_zpow, zpow_neg, map_ratCast]
    ring

/-- Projection to one Laurent coefficient, summing duplicated sparse entries. -/
def laurentCoefficient (p : Laurent) (j : ℤ) : ℚ :=
  (p.map (fun e ↦ if e.1 = j then e.2 else 0)).sum

/-- The empty sparse Laurent expression has coefficient zero at every exponent. -/
@[simp] theorem laurentCoefficient_nil (j : ℤ) : laurentCoefficient [] j = 0 := rfl

/-- The coefficient of a sparse Laurent list is the tail coefficient plus the head
coefficient when the head exponent matches the query. -/
@[simp] theorem laurentCoefficient_cons (e : ℤ × ℚ) (p : Laurent) (j : ℤ) :
    laurentCoefficient (e :: p) j = (if e.1 = j then e.2 else 0) +
      laurentCoefficient p j := rfl

/-- The coefficient at a fixed exponent of two concatenated Laurent lists is the
sum of their coefficients at that exponent. -/
@[simp] theorem laurentCoefficient_append (p q : Laurent) (j : ℤ) :
    laurentCoefficient (p ++ q) j = laurentCoefficient p j + laurentCoefficient q j := by
  simp [laurentCoefficient]

/-- Scaling a Laurent list by a rational scalar multiplies every coefficient by
that scalar. -/
@[simp] theorem laurentCoefficient_scale (a : ℚ) (p : Laurent) (j : ℤ) :
    laurentCoefficient (laurentScale a p) j = a * laurentCoefficient p j := by
  induction p with
  | nil => simp [laurentScale]
  | cons e p ih =>
    change (if e.1 = j then a * e.2 else 0) +
      laurentCoefficient (laurentScale a p) j =
      a * ((if e.1 = j then e.2 else 0) + laurentCoefficient p j)
    rw [ih]
    by_cases h : e.1 = j <;> simp [h, mul_add]

/-- Reversing Laurent exponents gives the coefficient at the negated query exponent. -/
@[simp] theorem laurentCoefficient_star (p : Laurent) (j : ℤ) :
    laurentCoefficient (laurentStar p) j = laurentCoefficient p (-j) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change (if -e.1 = j then e.2 else 0) + laurentCoefficient (laurentStar p) j =
      (if e.1 = -j then e.2 else 0) + laurentCoefficient p (-j)
    rw [ih]
    have h : -e.1 = j ↔ e.1 = -j := by omega
    simp only [h]

/-- Multiplication by a monomial of exponent `a` and coefficient `c` uses one
coefficient lookup at `j - a`, scaled by `c`. -/
theorem laurentCoefficient_monomial (a : ℤ) (c : ℚ) (p : Laurent) (j : ℤ) :
    laurentCoefficient (p.map (fun e ↦ (a + e.1, c * e.2))) j =
      c * laurentCoefficient p (j - a) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    simp only [List.map_cons, laurentCoefficient_cons, ih]
    have h : a + e.1 = j ↔ e.1 = j - a := by omega
    simp only [h]
    by_cases he : e.1 = j - a <;> simp [he, mul_add]

/-- The coefficient of a sparse Laurent product is the contribution from the
head of the left factor plus the tail product coefficient. The head contribution
is a scaled lookup in the right factor at the exponent shifted by the head. -/
@[simp] theorem laurentCoefficient_multiply_cons (e : ℤ × ℚ) (p q : Laurent) (j : ℤ) :
    laurentCoefficient (laurentMultiply (e :: p) q) j =
      e.2 * laurentCoefficient q (j - e.1) +
        laurentCoefficient (laurentMultiply p q) j := by
  change laurentCoefficient ((q.map (fun f ↦ (e.1 + f.1, e.2 * f.2))) ++
    laurentMultiply p q) j = _
  rw [laurentCoefficient_append, laurentCoefficient_monomial]

/-- A Laurent product with an empty left factor has zero coefficient at every exponent. -/
@[simp] theorem laurentCoefficient_multiply_nil (p : Laurent) (j : ℤ) :
    laurentCoefficient (laurentMultiply [] p) j = 0 := rfl

/-- Every stored exponent lies in the inclusive interval from `-n` to `n`. -/
def LaurentBounded (p : Laurent) (n : ℕ) : Prop :=
  p.all (fun e ↦ decide (-(n : ℤ) ≤ e.1 ∧ e.1 ≤ n)) = true

/-- Decide whether all stored Laurent exponents lie in the inclusive symmetric window. -/
instance instDecidableLaurentBounded (p : Laurent) (n : ℕ) : Decidable (LaurentBounded p n) :=
  inferInstanceAs (Decidable (_ = _))

/-- An exponent in the symmetric window contributes exactly once to the weighted finite sum. -/
theorem sum_fin_symmetric_window_single (n : ℕ) (j : ℤ) (a : ℂ) (φ : ℤ → ℂ)
    (hj : -(n : ℤ) ≤ j ∧ j ≤ n) :
    (∑ i : Fin (2 * n + 1),
      (if j = (i.val : ℤ) - n then a else 0) * φ ((i.val : ℤ) - n)) = a * φ j := by
  have ht : (j + n).toNat < 2 * n + 1 := by omega
  let t : Fin (2 * n + 1) := ⟨(j + n).toNat, ht⟩
  have hindex : (t.val : ℤ) - n = j := by dsimp [t]; omega
  rw [Finset.sum_eq_single t]
  · rw [ite_eq_left hindex.symm, hindex]
  · intro i _ hit
    have hne : j ≠ (i.val : ℤ) - n := by
      intro h
      apply hit
      apply Fin.ext
      have hval := congrArg (fun x : ℤ ↦ x + n) hindex
      omega
    rw [ite_eq_right hne, zero_mul]
  · simp

/-- For a sparse Laurent expression bounded by a symmetric window, summing its
coefficients in that window with arbitrary complex weights equals the termwise weighted sum. -/
theorem laurent_sum_coefficients_eq_weightedSum (p : Laurent) (n : ℕ) (hp : LaurentBounded p n)
    (φ : ℤ → ℂ) :
    (∑ i : Fin (2 * n + 1),
      (laurentCoefficient p ((i.val : ℤ) - n) : ℂ) * φ ((i.val : ℤ) - n)) =
      (p.map (fun e ↦ (e.2 : ℂ) * φ e.1)).sum := by
  induction p with
  | nil => simp [laurentCoefficient]
  | cons e p ih =>
    have he : -(n : ℤ) ≤ e.1 ∧ e.1 ≤ n := by
      exact of_decide_eq_true (List.all_eq_true.mp hp e List.mem_cons_self)
    have htail : LaurentBounded p n := by
      simp only [LaurentBounded, List.all_cons, Bool.and_eq_true] at hp ⊢
      exact hp.2
    simp only [laurentCoefficient, List.map_cons, List.sum_cons, Rat.cast_add,
      apply_ite, Rat.cast_zero, add_mul, Finset.sum_add_distrib]
    rw [sum_fin_symmetric_window_single n e.1 (e.2 : ℂ) φ he]
    exact congrArg ((e.2 : ℂ) * φ e.1 + ·) (ih htail)

/-- Bounded sparse Laurent expressions with equal coefficients throughout the
window have equal evaluations at every complex point. -/
theorem evaluateLaurent_eq_of_coefficients (p q : Laurent) (n : ℕ)
    (hp : LaurentBounded p n) (hq : LaurentBounded q n)
    (h : ∀ i : Fin (2 * n + 1), laurentCoefficient p ((i.val : ℤ) - n) =
      laurentCoefficient q ((i.val : ℤ) - n)) (z : ℂ) :
    evaluateLaurent p z = evaluateLaurent q z := by
  rw [evaluateLaurent, evaluateLaurent,
    ← laurent_sum_coefficients_eq_weightedSum p n hp (z ^ ·),
    ← laurent_sum_coefficients_eq_weightedSum q n hq (z ^ ·)]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

/-- On the unit circle, the symmetrized Laurent expression evaluates to the average
of the original value and its complex conjugate. -/
lemma evaluate_laurentRealPart (p : Laurent) {z : ℂ} (hz : ‖z‖ = 1) :
    evaluateLaurent (laurentRealPart p) z =
      (1 / 2 : ℂ) * (evaluateLaurent p z + star (evaluateLaurent p z)) := by
  simp only [laurentRealPart, evaluateLaurent_scale, evaluateLaurent_append,
    evaluateLaurent_star _ hz, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

/-- Permuting a sparse rational Laurent list preserves its evaluation at every complex point. -/
theorem evaluateLaurent_perm {p q : Laurent} (h : p.Perm q) (z : ℂ) :
    evaluateLaurent p z = evaluateLaurent q z :=
  (h.map (fun e : ℤ × ℚ ↦ (e.2 : ℂ) * z ^ e.1)).sum_eq

/-- Reversing a finite Laurent list preserves its evaluation at every complex point. -/
theorem evaluateLaurent_reverse (p : Laurent) (z : ℂ) :
    evaluateLaurent p.reverse z = evaluateLaurent p z :=
  evaluateLaurent_perm (List.reverse_perm p) z

end ADMM.UnitCircle.LowerCertificate
