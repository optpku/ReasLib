/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file and Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Algebra.Polynomial.HomogeneousHorner
public import ReasLib.Algebra.Polynomial.RatCoefficients
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Dense integer polynomial coefficients

`Polynomial.Int` represents coefficients as integer lists in ascending degree order.
It provides zero-padded arithmetic, convolution, and Horner evaluation, together with
lemmas relating these operations to coefficient lookup and rational casting.

For a polynomial of degree at most `n`, `affine` computes the integer coefficients
obtained by substituting `A / S + (B / S) * X` and clearing the denominator `S^n`
when `S ≠ 0`. The module proves bounds on the resulting coefficients and gives a
homogeneous Horner formula for evaluating the transformed list at an integer base.
For two lists of the same length whose coefficients have absolute value at most `M`,
equal Horner encodings at a base greater than `2 * M` imply equality of the lists.
-/

@[expose] public section

namespace Polynomial.Int

open scoped BigOperators

/-- Cast each ascending integer coefficient to a rational, preserving list length. -/
def toRational (p : List ℤ) : Polynomial.Rat.Coefficients := p.map (fun a : ℤ ↦ (a : ℚ))

/-- Tabulating an integer coefficient list by zero-default lookup at width `n`
preserves real Horner evaluation after rational casting when the list has length at most `n`. -/
theorem evaluate_getD (n : ℕ) (p : List ℤ) (hp : p.length ≤ n) (x : ℝ) :
    Polynomial.Rat.evaluate (List.ofFn (fun i : Fin n ↦ (p.getD i 0 : ℚ))) x =
      Polynomial.Rat.evaluate (toRational p) x := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hp0, toRational]
  | succ n ih =>
    cases p with
    | nil =>
      simp [toRational, List.ofFn_const, Polynomial.Rat.evaluate_zeroes]
    | cons a p =>
      rw [List.ofFn_succ, Polynomial.Rat.evaluate_cons]
      change ((a : ℚ) : ℝ) + x * Polynomial.Rat.evaluate
        (List.ofFn (fun i : Fin n ↦ (p.getD i 0 : ℚ))) x =
        ((a : ℚ) : ℝ) + x * Polynomial.Rat.evaluate (toRational p) x
      rw [ih p (by simpa using hp)]

/-- Add ascending integer coefficient lists with zero padding, retaining the longer list's tail. -/
def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

/-- Multiply each integer coefficient on the left by the same scalar. -/
def scale (a : ℤ) (p : List ℤ) : List ℤ := p.map (a * ·)

/-- Sum a list of integer coefficient lists by folding zero-padded addition from the right. -/
def sum (ps : List (List ℤ)) : List ℤ := ps.foldr add []

/-- Coefficientwise rational casting preserves zero-padded addition. -/
theorem cast_add (p q : List ℤ) : toRational (add p q) = Polynomial.Rat.add (toRational p) (toRational q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      change (((a + b : ℤ) : ℚ) :: toRational (add p q)) = _
      rw [_root_.Int.cast_add, ih]
      rfl

/-- Casting a scaled integer coefficient list agrees with scaling by the cast scalar. -/
theorem cast_scale (a : ℤ) (p : List ℤ) :
    toRational (scale a p) = Polynomial.Rat.scale (a : ℚ) (toRational p) := by
  simp only [toRational, scale, Polynomial.Rat.scale, List.map_map, Function.comp_def, _root_.Int.cast_mul]

/-- Casting a sum of integer coefficient lists agrees with summing their rational casts. -/
theorem cast_sum (ps : List (List ℤ)) :
    toRational (sum ps) = Polynomial.Rat.sum (ps.map toRational) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change toRational (add p (sum ps)) = Polynomial.Rat.add (toRational p) _
    rw [cast_add, ih]
    rfl

/-- Compute the integer numerator list for substitution at `A / S + (B / S) * X`.
For nonzero `S`, the rational coefficients share the denominator `S^n`. -/
def affine (n : ℕ) (p : Fin (n + 1) → ℤ) (A B S : ℤ) : List ℤ :=
  List.ofFn (fun j : Fin (n + 1) ↦ ∑ k : Fin (n + 1),
    if (j : ℕ) ≤ (k : ℕ) then
      p k * (Nat.fast_choose k j : ℤ) * A ^ ((k : ℕ) - j) * B ^ (j : ℕ) *
        S ^ (n - k)
    else 0)

/-- Compute the ascending integer affine coefficient list using a supplied binomial evaluator.
The term of input degree `k` carries the factor `S ^ (n - k)`. -/
def affineWithChoose (choose : ℕ → ℕ → ℕ) (n : ℕ) (p : Fin (n + 1) → ℤ)
    (A B S : ℤ) : List ℤ :=
  List.ofFn (fun j : Fin (n + 1) ↦ ∑ k : Fin (n + 1),
    if (j : ℕ) ≤ (k : ℕ) then
      p k * (choose k j : ℤ) * A ^ ((k : ℕ) - j) * B ^ (j : ℕ) * S ^ (n - k)
    else 0)

/-- Pointwise agreement with `Nat.fast_choose` gives the standard integer affine list
for all integer parameters `A`, `B` and `S`. -/
theorem affineWithChoose_eq_affine (choose : ℕ → ℕ → ℕ)
    (h : ∀ n k, choose n k = Nat.fast_choose n k) (n : ℕ)
    (p : Fin (n + 1) → ℤ) (A B S : ℤ) :
    affineWithChoose choose n p A B S = affine n p A B S := by
  simp only [affineWithChoose, affine, h]

/-- Compute the degree-`j` integer affine coefficient using the supplied binomial
and power evaluators, with the contribution of input degree `k` scaled by `ps (n - k)`. -/
def affineCoefficient (choose : ℕ → ℕ → ℕ) (pa pb ps : ℕ → ℤ)
    (n : ℕ) (p : Fin (n + 1) → ℤ) (j : ℕ) : ℤ :=
  ∑ k : Fin (n + 1), if j ≤ (k : ℕ) then
    p k * (choose k j : ℤ) * pa ((k : ℕ) - j) * pb j * ps (n - k)
    else 0

/-- Compute the ascending integer affine coefficient list using a supplied binomial evaluator
and three supplied power evaluators. When those evaluators compute binomial coefficients and
powers of `A`, `B`, and nonzero `S`, the list gives the numerators for substitution at
`A / S + (B / S) * X` with common denominator `S^n`. -/
def fastAffine (choose : ℕ → ℕ → ℕ) (pa pb ps : ℕ → ℤ)
    (n : ℕ) (p : Fin (n + 1) → ℤ) : List ℤ :=
  List.ofFn (fun j : Fin (n + 1) ↦ affineCoefficient choose pa pb ps n p j)

/-- Pointwise agreement of the supplied evaluators with `Nat.fast_choose` and powers of
`A`, `B`, and `S` gives the standard integer affine coefficient list. -/
theorem fastAffine_sound (choose : ℕ → ℕ → ℕ) (pa pb ps : ℕ → ℤ)
    (A B S : ℤ) (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hpa : ∀ m, pa m = A ^ m) (hpb : ∀ m, pb m = B ^ m)
    (hps : ∀ m, ps m = S ^ m) (n : ℕ) (p : Fin (n + 1) → ℤ) :
    fastAffine choose pa pb ps n p = affine n p A B S := by
  simp only [fastAffine, affineCoefficient, affine, hchoose, hpa, hpb, hps]

/-- For nonzero `S`, casting the integer affine list gives the rational coefficient list
for substitution at `A / S + (B / S) * X`, scaled by `S^n`. -/
theorem cast_affine (n : ℕ) (p : Fin (n + 1) → ℤ) (A B S : ℤ) (hS : S ≠ 0) :
    toRational (affine n p A B S) =
      Polynomial.Rat.scale ((S : ℚ) ^ n)
        (Polynomial.Rat.affineCoefficients n (fun k ↦ (p k : ℚ)) ((A : ℚ) / S) ((B : ℚ) / S)) := by
  simp only [toRational, affine, Polynomial.Rat.affineCoefficients, Polynomial.Rat.scale,
    List.map_ofFn, Function.comp_def]
  congr 1
  funext j
  simp only [_root_.Int.cast_sum, apply_ite, _root_.Int.cast_mul, _root_.Int.cast_natCast,
    _root_.Int.cast_pow, _root_.Int.cast_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hj
  · have hk : (k : ℕ) ≤ n := by omega
    have hSq : (S : ℚ) ≠ 0 := _root_.Int.cast_ne_zero.mpr hS
    have he : n = (n - (k : ℕ)) + ((k : ℕ) - (j : ℕ)) + (j : ℕ) := by omega
    have hpow := congrArg (fun m : ℕ ↦ (S : ℚ) ^ m) he
    rw [pow_add, pow_add] at hpow
    rw [hpow, div_pow, div_pow]
    field_simp
  · simp

/-- Convolve ascending integer coefficients using zero-padded addition and a one-degree shift of the recursive product. -/
def multiply : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | a :: p, q => add (scale a q) (0 :: multiply p q)

/-- Convolve ascending integer coefficient lists, retaining the zero padding
from each left coefficient even when the right list is empty. -/
def multiplyPadded : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (q.map (fun b => a * b)) (0 :: multiplyPadded p q)

/-- Subtract ascending integer coefficient lists by adding the negated second list. -/
def subtract (p q : List ℤ) : List ℤ := add p (scale (-1) q)

/-- Form the ascending coefficient list of a monomial, with `n` zeros followed by `a`. -/
def monomial (n : ℕ) (a : ℤ) : List ℤ := List.replicate n 0 ++ [a]

/-- A zero-default coefficient of zero-padded addition is the sum of the input coefficients. -/
theorem coefficient_add (p q : List ℤ) (k : ℕ) :
    (add p q).getD k 0 = p.getD k 0 + q.getD k 0 := by
  induction k generalizing p q with
  | zero => cases p <;> cases q <;> simp [add]
  | succ k ih =>
    cases p with
    | nil => simp [add]
    | cons a p =>
      cases q with
      | nil => simp [add]
      | cons b q =>
        change (add p q).getD k 0 = p.getD k 0 + q.getD k 0
        exact ih p q

/-- A zero-default coefficient of a scaled list is the input coefficient multiplied on the left by the scalar. -/
theorem coefficient_scale (a : ℤ) (p : List ℤ) (k : ℕ) :
    (scale a p).getD k 0 = a * p.getD k 0 := by
  induction k generalizing p with
  | zero => cases p <;> simp [scale]
  | succ k ih =>
    cases p with
    | nil => simp [scale]
    | cons b p =>
      change (scale a p).getD k 0 = a * p.getD k 0
      exact ih p

/-- A zero-default coefficient of Horner convolution is a finite sum of exact input
coefficient products over indices of the first list at most the output index. -/
theorem coefficient_multiply (p q : List ℤ) (k : ℕ) :
    (multiply p q).getD k 0 =
      ∑ i ∈ Finset.range p.length,
        if i ≤ k then p.getD i 0 * q.getD (k - i) 0 else 0 := by
  induction p generalizing q k with
  | nil => simp [multiply]
  | cons a p ih =>
    cases q with
    | nil => simp [multiply]
    | cons b q =>
      change (add (scale a (b :: q))
        (0 :: multiply p (b :: q))).getD k 0 = _
      rw [coefficient_add, coefficient_scale]
      cases k with
      | zero =>
        simp only [List.getD_cons_zero, List.length_cons]
        rw [Finset.sum_range_succ']
        simp
      | succ k =>
        simp only [List.getD_cons_succ]
        rw [ih]
        simp only [List.length_cons]
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, Nat.sub_zero, zero_le, ite_true,
          List.getD_cons_succ, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
        ring

/-- Zero-padded addition has the length of the longer input list. -/
theorem length_add (p q : List ℤ) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      change (add p q).length + 1 = max (p.length + 1) (q.length + 1)
      rw [ih]
      omega

/-- Scaling preserves the length of the coefficient list, including when the scalar is zero. -/
theorem length_scale (a : ℤ) (p : List ℤ) : (scale a p).length = p.length := by
  simp only [scale, List.length_map]

/-- Convolution of two nonempty coefficient lists has length equal to the sum of their lengths minus one. -/
theorem length_multiply {p q : List ℤ} (hp : p ≠ []) (hq : q ≠ []) :
    (multiply p q).length = p.length + q.length - 1 := by
  induction p generalizing q with
  | nil => exact False.elim (hp rfl)
  | cons a p ih =>
    cases q with
    | nil => exact False.elim (hq rfl)
    | cons b q =>
      change (add (scale a (b :: q))
        (0 :: multiply p (b :: q))).length = _
      rw [length_add, length_scale, List.length_cons, List.length_cons]
      by_cases hpn : p = []
      · subst p
        simp only [multiply, List.length_nil, List.length_cons]
        omega
      · rw [ih hpn (by simp)]
        simp only [List.length_cons]
        omega

/-- A zero-default coefficient of the difference is the difference of the input coefficients. -/
theorem coefficient_subtract (p q : List ℤ) (k : ℕ) :
    (subtract p q).getD k 0 = p.getD k 0 - q.getD k 0 := by
  rw [subtract, coefficient_add, coefficient_scale]
  ring

/-- The zero-default coefficient of a monomial is its given value at the designated degree and zero elsewhere. -/
theorem coefficient_monomial (n : ℕ) (a : ℤ) (k : ℕ) :
    (monomial n a).getD k 0 = if k = n then a else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [monomial]
    | succ k => simp [monomial]
  | succ n ih =>
    cases k with
    | zero => simp [monomial]
    | succ k =>
      change (monomial n a).getD k 0 = _
      simpa only [Nat.succ.injEq] using ih k

/-- Ascending integer coefficients, evaluated by Horner recursion over ℂ. -/
noncomputable def evaluate : List ℤ → ℂ → ℂ
  | [], _ => 0
  | a :: p, z => (a : ℂ) + z * evaluate p z

/-- The empty integer coefficient list evaluates to zero at every complex point. -/
@[simp] theorem evaluate_nil (z : ℂ) : evaluate [] z = 0 := rfl
/-- A Horner step adds the constant coefficient to the point times the evaluation of the remaining coefficients. -/
@[simp] theorem evaluate_cons (a : ℤ) (p : List ℤ) (z : ℂ) :
    evaluate (a :: p) z = (a : ℂ) + z * evaluate p z := rfl

/-- Zero-padded addition evaluates to the sum of the two complex values. -/
theorem evaluate_add (p q : List ℤ) (z : ℂ) :
    evaluate (add p q) z = evaluate p z + evaluate q z := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp [add, ih]; ring

/-- Scaling the integer coefficients scales their complex evaluation by the cast scalar. -/
theorem evaluate_scale (a : ℤ) (p : List ℤ) (z : ℂ) :
    evaluate (scale a p) z = (a : ℂ) * evaluate p z := by
  induction p with
  | nil => simp [scale]
  | cons b p ih =>
    change ((a * b : ℤ) : ℂ) + z * evaluate (scale a p) z = _
    rw [_root_.Int.cast_mul, ih, evaluate_cons]
    ring

/-- Exact integer convolution evaluates to the product of the two complex values. -/
theorem evaluate_multiply (p q : List ℤ) (z : ℂ) :
    evaluate (multiply p q) z = evaluate p z * evaluate q z := by
  induction p generalizing q with
  | nil => simp [multiply]
  | cons a p ih =>
    cases q with
    | nil => simp [multiply]
    | cons b q => simp [multiply, evaluate_add, evaluate_scale, ih]; ring

/-- Dense integer subtraction evaluates to the difference of the two complex values. -/
theorem evaluate_subtract (p q : List ℤ) (z : ℂ) :
    evaluate (subtract p q) z = evaluate p z - evaluate q z := by
  rw [subtract, evaluate_add, evaluate_scale]
  push_cast
  ring

/-- The coefficient `a` at degree `n` evaluates to the cast coefficient times the `n`th power. -/
theorem evaluate_monomial (n : ℕ) (a : ℤ) (z : ℂ) :
    evaluate (monomial n a) z = (a : ℂ) * z ^ n := by
  induction n with
  | zero => simp [monomial]
  | succ n ih =>
    change evaluate (0 :: monomial n a) z = _
    rw [evaluate_cons, _root_.Int.cast_zero, zero_add, ih, pow_succ]
    ring

/-- Ascending integer coefficients evaluated by a computable Horner fold. -/
def encoded (b : ℤ) (p : List ℤ) : ℤ :=
  p.foldr (fun a r ↦ a + b * r) 0

/-- The empty coefficient list encodes as zero at every integer base. -/
@[simp] theorem encoded_nil (b : ℤ) : encoded b [] = 0 := rfl

/-- The encoding of a nonempty list is its head plus the base times the tail encoding. -/
@[simp] theorem encoded_cons (b a : ℤ) (p : List ℤ) :
    encoded b (a :: p) = a + b * encoded b p := rfl

/-- The encoding of an ascending integer coefficient vector at base `b` is its power sum. -/
theorem encoded_ofFn (b : ℤ) (n : ℕ) (p : Fin (n + 1) → ℤ) :
    encoded b (List.ofFn p) = ∑ k : Fin (n + 1), p k * b ^ (k : ℕ) := by
  induction n with
  | zero => simp [encoded]
  | succ n ih =>
    rw [List.ofFn_succ, encoded_cons, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.val_succ, pow_succ]
    ring

/-- The direct affine coefficient formula is a homogeneous substitution
when evaluated at any integer encoding base. This includes `S = 0`. -/
theorem encoded_affine (b : ℤ) (n : ℕ) (p : Fin (n + 1) → ℤ) (A B S : ℤ) :
    encoded b (affine n p A B S) =
      ∑ k : Fin (n + 1), p k * (A + B * b) ^ (k : ℕ) * S ^ (n - k) := by
  unfold affine
  rw [encoded_ofFn]
  simp only [← Nat.choose_eq_fast_choose]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hsub : (Finset.range (n + 1)).filter (fun j ↦ j ≤ (k : ℕ)) =
      Finset.range ((k : ℕ) + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hfin := Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (if j ≤ (k : ℕ) then
      p k * (Nat.choose k j : ℤ) * A ^ ((k : ℕ) - j) * B ^ j * S ^ (n - k)
      else 0) * b ^ j) (n + 1)
  calc
    (∑ j : Fin (n + 1),
      (if (j : ℕ) ≤ (k : ℕ) then
        p k * (Nat.choose k j : ℤ) * A ^ ((k : ℕ) - j) * B ^ (j : ℕ) *
          S ^ (n - k) else 0) * b ^ (j : ℕ)) =
        ∑ j ∈ Finset.range (n + 1), if j ≤ (k : ℕ) then
          p k * (Nat.choose k j : ℤ) * A ^ ((k : ℕ) - j) * B ^ j *
            S ^ (n - k) * b ^ j else 0 := by
      simpa only [ite_mul, zero_mul] using hfin
    _ = ∑ j ∈ Finset.range ((k : ℕ) + 1),
        p k * (Nat.choose k j : ℤ) * A ^ ((k : ℕ) - j) * B ^ j *
          S ^ (n - k) * b ^ j := by
      rw [← Finset.sum_filter, hsub]
    _ = p k * (B * b + A) ^ (k : ℕ) * S ^ (n - k) := by
      rw [add_pow, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    _ = _ := by rw [add_comm (B * b)]

/-- The affine encoding can be computed by a linear number of integer ring
operations, without constructing the transformed coefficient list. -/
theorem encoded_affine_homogeneous (b : ℤ) (n : ℕ)
    (p : Fin (n + 1) → ℤ) (A B S : ℤ) :
    encoded b (affine n p A B S) =
      Polynomial.homogeneousHorner (A + B * b) S (List.ofFn p) := by
  rw [encoded_affine, Polynomial.homogeneousHorner_ofFn_degree]

/-- Every coefficient has the specified absolute bound. -/
def Bounded (p : List ℤ) (M : ℤ) : Prop := ∀ a ∈ p, |a| ≤ M

/-- Removing the head preserves the coefficientwise absolute bound. -/
theorem Bounded.tail {a M : ℤ} {p : List ℤ} (h : Bounded (a :: p) M) :
    Bounded p M := fun _ ha ↦ h _ (List.mem_cons_of_mem _ ha)

/-- The head of a bounded coefficient list satisfies the same absolute bound. -/
theorem Bounded.head {a M : ℤ} {p : List ℤ} (h : Bounded (a :: p) M) :
    |a| ≤ M := h _ (List.mem_cons_self ..)

/-- If the Boolean absolute-bound test succeeds for every coefficient, the list is bounded. -/
theorem bounded_of_all {p : List ℤ} {M : ℤ}
    (h : p.all (fun a ↦ decide (|a| ≤ M)) = true) : Bounded p M := by
  intro a ha
  exact of_decide_eq_true ((List.all_eq_true.mp h) a ha)

/-- Integer encoding sends zero-padded coefficientwise addition to addition. -/
theorem encoded_add (b : ℤ) (p q : List ℤ) :
    encoded b (Polynomial.Int.add p q) = encoded b p + encoded b q := by
  induction p generalizing q with
  | nil => simp only [Polynomial.Int.add, encoded_nil, zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [Polynomial.Int.add, encoded_nil, add_zero]
    | cons c q =>
      simp only [Polynomial.Int.add, encoded_cons, ih]
      ring

/-- Scaling an integer coefficient list scales its integer encoding by the same factor. -/
theorem encoded_scale (b a : ℤ) (p : List ℤ) :
    encoded b (Polynomial.Int.scale a p) = a * encoded b p := by
  induction p with
  | nil => simp only [Polynomial.Int.scale, List.map_nil, encoded_nil, mul_zero]
  | cons c p ih =>
    change a * c + b * encoded b (Polynomial.Int.scale a p) =
      a * (c + b * encoded b p)
    rw [ih]
    ring

/-- Encoding a sum of coefficient lists gives the sum of their encodings. -/
theorem encoded_sum (b : ℤ) (ps : List (List ℤ)) :
    encoded b (Polynomial.Int.sum ps) = (ps.map (encoded b)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change encoded b (Polynomial.Int.add p (Polynomial.Int.sum ps)) = _
    rw [encoded_add, ih]
    rfl

/-- A multiple strictly smaller in absolute value than its positive divisor
must vanish. -/
theorem eq_zero_of_dvd_of_abs_lt {b a : ℤ} (hb : 0 < b)
    (hdiv : b ∣ a) (hsmall : |a| < b) : a = 0 := by
  apply _root_.Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  rw [← Nat.cast_lt (α := ℤ), _root_.Int.natCast_natAbs, _root_.Int.natCast_natAbs]
  simpa only [abs_of_pos hb] using hsmall

/-- For two lists of equal length with coefficients bounded in absolute value by `M ≥ 0`,
equal encodings at a base greater than `2 * M` imply equality of the lists.
The equal-length hypothesis retains trailing zero coefficients. -/
theorem eq_of_encoded_eq {b M : ℤ} (hM : 0 ≤ M) (hb : 2 * M < b)
    {p q : List ℤ} (hlen : p.length = q.length)
    (hp : Bounded p M) (hq : Bounded q M) (heq : encoded b p = encoded b q) :
    p = q := by
  have hbpos : 0 < b := by omega
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons c q => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons a p ih =>
    cases q with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons c q =>
      have hdvd : b ∣ a - c := by
        refine ⟨encoded b q - encoded b p, ?_⟩
        simp only [encoded_cons] at heq
        nlinarith
      have hsmall : |a - c| < b := by
        calc
          |a - c| ≤ |a| + |c| := abs_sub a c
          _ ≤ M + M := add_le_add hp.head hq.head
          _ < b := by omega
      have hac : a = c := sub_eq_zero.mp (eq_zero_of_dvd_of_abs_lt hbpos hdvd hsmall)
      subst c
      have htail : encoded b p = encoded b q := by
        simp only [encoded_cons] at heq
        exact mul_left_cancel₀ hbpos.ne' (add_left_cancel heq)
      have hlength : p.length = q.length := by
        simpa only [List.length_cons, Nat.succ.injEq] using hlen
      exact congrArg (List.cons a) (ih hlength hp.tail hq.tail htail)

/-- A list of any number of zero coefficients encodes as zero. -/
@[simp] theorem encoded_replicate_zero (b : ℤ) (n : ℕ) :
    encoded b (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, encoded_cons, ih, mul_zero, add_zero]

/-- For coefficients bounded by a nonnegative `M`, the weaker base bound `M < b`
suffices to recover a list with encoding zero as a list of zeros of the same length. -/
theorem eq_replicate_zero_of_encoded_eq_zero {b M : ℤ}
    (hM : 0 ≤ M) (hb : M < b) {p : List ℤ}
    (hp : Bounded p M) (heq : encoded b p = 0) :
    p = List.replicate p.length 0 := by
  have hbpos : 0 < b := lt_of_le_of_lt hM hb
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hdvd : b ∣ a := by
      refine ⟨-encoded b p, ?_⟩
      simp only [encoded_cons] at heq
      nlinarith
    have ha : a = 0 := eq_zero_of_dvd_of_abs_lt hbpos hdvd (hp.head.trans_lt hb)
    have ht : encoded b p = 0 := by
      simp only [encoded_cons, ha, zero_add] at heq
      exact (mul_eq_zero.mp heq).resolve_left hbpos.ne'
    simpa only [List.length_cons, List.replicate_succ, ha] using
      congrArg (List.cons a) (ih hp.tail ht)

/-- Horner evaluation in any ring, using the same ascending coefficients. -/
def horner {R : Type*} [Ring R] (x : R) (p : List ℤ) : R :=
  p.foldr (fun (a : ℤ) (r : R) ↦ (a : R) + x * r) 0

/-- Horner evaluation of the empty coefficient list is zero in any ring. -/
@[simp] theorem horner_nil {R : Type*} [Ring R] (x : R) : horner x [] = 0 := rfl

/-- Horner evaluation adds the cast head to the argument times the tail evaluation. -/
@[simp] theorem horner_cons {R : Type*} [Ring R] (x : R) (a : ℤ) (p : List ℤ) :
    horner x (a :: p) = (a : R) + x * horner x p := rfl

/-- Horner evaluation at a point of a commutative ring preserves zero-padded addition. -/
theorem horner_add {R : Type*} [CommRing R] (x : R) (p q : List ℤ) :
    horner x (add p q) = horner x p + horner x q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      simp only [add, horner_cons, ih, _root_.Int.cast_add]
      ring

/-- Horner evaluation of coefficients multiplied by an integer is the original
evaluation multiplied by that integer's cast. -/
theorem horner_map_mul {R : Type*} [CommRing R] (x : R) (a : ℤ) (q : List ℤ) :
    horner x (q.map (fun b => a * b)) = (a : R) * horner x q := by
  induction q with
  | nil => simp
  | cons b q ih =>
    simp only [List.map_cons, horner_cons, ih, _root_.Int.cast_mul]
    ring

/-- Horner evaluation at a point of a commutative ring turns padded convolution
into multiplication. -/
theorem horner_multiplyPadded {R : Type*} [CommRing R] (x : R) (p q : List ℤ) :
    horner x (multiplyPadded p q) = horner x p * horner x q := by
  induction p with
  | nil => simp [multiplyPadded]
  | cons a p ih =>
    simp only [multiplyPadded, horner_add, horner_map_mul, horner_cons, ih, _root_.Int.cast_zero]
    ring

/-- The computable integer encoding is exact Horner evaluation after casting. -/
theorem cast_encoded {R : Type*} [Ring R] (b : ℤ) (p : List ℤ) :
    (encoded b p : R) = horner (b : R) p := by
  induction p with
  | nil => simp only [encoded_nil, _root_.Int.cast_zero, horner_nil]
  | cons a p ih =>
    simp only [encoded_cons, _root_.Int.cast_add, _root_.Int.cast_mul, ih, horner_cons]

/-- Equal-length lists with coefficients bounded in absolute value by `M ≥ 0` and equal
encodings at a base greater than `2 * M` have equal Horner evaluations in any ring. -/
theorem horner_eq_of_encoded_eq {R : Type*} [Ring R] {b M : ℤ}
    (hM : 0 ≤ M) (hb : 2 * M < b) {p q : List ℤ}
    (hlen : p.length = q.length) (hp : Bounded p M) (hq : Bounded q M)
    (heq : encoded b p = encoded b q) (x : R) : horner x p = horner x q := by
  rw [eq_of_encoded_eq hM hb hlen hp hq heq]

/-- Evaluating the rational casts of the coefficients at a real argument agrees
with direct Horner evaluation in ℝ. -/
theorem evaluate_toRational (p : List ℤ) (x : ℝ) :
    Polynomial.Rat.evaluate (Polynomial.Int.toRational p) x = horner x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (((a : ℚ) : ℝ) + x * Polynomial.Rat.evaluate (Polynomial.Int.toRational p) x) =
      (a : ℝ) + x * horner x p
    rw [_root_.Rat.cast_intCast, ih]

/-- Equal-length lists with coefficients bounded by a nonnegative `M` and equal
encodings at a base greater than `2 * M` have equal real evaluations after rational casting. -/
theorem evaluate_toRational_eq_of_encoded_eq {b M : ℤ}
    (hM : 0 ≤ M) (hb : 2 * M < b) {p q : List ℤ}
    (hlen : p.length = q.length) (hp : Bounded p M) (hq : Bounded q M)
    (heq : encoded b p = encoded b q) (x : ℝ) :
    Polynomial.Rat.evaluate (Polynomial.Int.toRational p) x =
      Polynomial.Rat.evaluate (Polynomial.Int.toRational q) x := by
  rw [eq_of_encoded_eq hM hb hlen hp hq heq]

/-- The uniform absolute bound for integer affine coefficients of degree parameter `n`,
with input coefficient bound `P` and affine parameter bound `R`. -/
def affineBound (n : ℕ) (P R : ℤ) : ℤ :=
  ((n + 1 : ℕ) : ℤ) * P * 2 ^ n * R ^ n

/-- The affine coefficient bound is nonnegative when `P` is nonnegative and `R ≥ 1`. -/
theorem affineBound_nonneg (n : ℕ) {P R : ℤ} (hP : 0 ≤ P) (hR : 1 ≤ R) :
    0 ≤ affineBound n P R := by
  unfold affineBound
  positivity

/-- For a correct binomial evaluator, the absolute value of the integer binomial
coefficient at `a, j` is bounded by `2 ^ n` whenever `a ≤ n`. -/
theorem abs_choose_le_two_pow (choose : ℕ → ℕ → ℕ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k) (a j n : ℕ) (ha : a ≤ n) :
    |(choose a j : ℤ)| ≤ (2 : ℤ) ^ n := by
  rw [abs_of_nonneg (_root_.Int.natCast_nonneg _)]
  have hc : (choose a j : ℤ) ≤ (2 : ℤ) ^ a := by
    have h := Nat.choose_le_two_pow a j
    rw [Nat.choose_eq_fast_choose] at h
    rw [hchoose]
    exact_mod_cast h
  exact hc.trans (pow_le_pow_right₀ (by norm_num) ha)

/-- Bounds on the input coefficients and affine parameters give an absolute bound on
the transformed coefficient at every natural index, without evaluating any transformed coefficient. -/
theorem abs_affineCoefficient_le (n : ℕ) (p : Fin (n + 1) → ℤ)
    {P R A B S : ℤ} (hP : 0 ≤ P) (hR : 1 ≤ R)
    (hp : ∀ k, |p k| ≤ P) (hA : |A| ≤ R) (hB : |B| ≤ R) (hS : |S| ≤ R)
    (j : ℕ) :
    |affineCoefficient Nat.fast_choose
      (fun m ↦ A ^ m) (fun m ↦ B ^ m) (fun m ↦ S ^ m) n p j| ≤
      affineBound n P R := by
  let f : Fin (n + 1) → ℤ := fun k ↦ if j ≤ (k : ℕ) then
    p k * (Nat.fast_choose k j : ℤ) * A ^ ((k : ℕ) - j) * B ^ j * S ^ (n - k)
    else 0
  have hterm (k : Fin (n + 1)) : |f k| ≤ P * 2 ^ n * R ^ n := by
    by_cases hj : j ≤ (k : ℕ)
    · have hk : (k : ℕ) ≤ n := by omega
      have hc := abs_choose_le_two_pow Nat.fast_choose (fun _ _ ↦ rfl) k j n hk
      rw [abs_of_nonneg (_root_.Int.natCast_nonneg _)] at hc
      have hw : |A| ^ ((k : ℕ) - j) * |B| ^ j * |S| ^ (n - k) ≤ R ^ n := by
        calc
          _ ≤ R ^ ((k : ℕ) - j) * R ^ j * R ^ (n - k) := by gcongr
          _ = R ^ n := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
      have hpc : |p k| * (Nat.fast_choose k j : ℤ) ≤ P * 2 ^ n :=
        mul_le_mul (hp k) hc (_root_.Int.natCast_nonneg _) hP
      calc
        |f k| = (|p k| * (Nat.fast_choose k j : ℤ)) *
            (|A| ^ ((k : ℕ) - j) * |B| ^ j * |S| ^ (n - k)) := by
          simp only [f, ite_eq_left hj, abs_mul, abs_pow,
            abs_of_nonneg (_root_.Int.natCast_nonneg _)]
          ring
        _ ≤ _ := mul_le_mul hpc hw (by positivity) (by positivity)
    · simp only [f, ite_eq_right hj, abs_zero]
      positivity
  calc
    _ = |∑ k, f k| := rfl
    _ ≤ ∑ k, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (n + 1), P * 2 ^ n * R ^ n :=
      Finset.sum_le_sum (fun k _ ↦ hterm k)
    _ = affineBound n P R := by simp [affineBound, mul_assoc]

/-- The affine coefficient list satisfies the uniform absolute bound when the input
coefficients are bounded by `P` and the affine parameters by `R`. -/
theorem bounded_affine (n : ℕ) (p : Fin (n + 1) → ℤ)
    {P R A B S : ℤ} (hP : 0 ≤ P) (hR : 1 ≤ R) (hp : ∀ k, |p k| ≤ P)
    (hA : |A| ≤ R) (hB : |B| ≤ R) (hS : |S| ≤ R) :
    Bounded (affine n p A B S) (affineBound n P R) := by
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact abs_affineCoefficient_le n p hP hR hp hA hB hS j

/-- Scaling an integer coefficient list multiplies its absolute bound by the absolute
value of the scalar. -/
theorem Bounded.scale {p : List ℤ} {M : ℤ} (hp : Bounded p M) (a : ℤ) :
    Bounded (scale a p) (|a| * M) := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hp x hx) (abs_nonneg a)

/-- Increasing a coefficient bound preserves boundedness of the list. -/
theorem Bounded.mono {p : List ℤ} {M N : ℤ} (hp : Bounded p M) (hMN : M ≤ N) :
    Bounded p N := fun a ha ↦ (hp a ha).trans hMN

/-- Sum of absolute values of the coefficients. -/
def l1 : List ℤ → ℤ
  | [] => 0
  | a :: p => |a| + l1 p

/-- The empty coefficient list has norm zero. -/
@[simp] lemma l1_nil : l1 [] = 0 := rfl

/-- The coefficient norm is the absolute value of the head plus the norm of the tail. -/
@[simp] lemma l1_cons (a : ℤ) (p : List ℤ) : l1 (a :: p) = |a| + l1 p := rfl

/-- The integer coefficient norm is nonnegative. -/
lemma l1_nonneg (p : List ℤ) : 0 ≤ l1 p := by
  induction p with
  | nil => simp
  | cons a p ih => have := abs_nonneg a; simp only [l1_cons]; omega

/-- The absolute value of each coefficient is at most the coefficient norm. -/
lemma abs_le_l1 : ∀ (p : List ℤ) (a : ℤ), a ∈ p → |a| ≤ l1 p := by
  intro p
  induction p with
  | nil => intro a ha; cases ha
  | cons c p ih =>
    intro a ha
    rcases List.mem_cons.1 ha with h | h
    · subst h; have := l1_nonneg p; simp only [l1_cons]; omega
    · have := ih a h; have := abs_nonneg c; simp only [l1_cons]; omega

/-- Zero-padded addition satisfies the triangle inequality for the coefficient norm. -/
lemma l1_add_le (p q : List ℤ) : l1 (add p q) ≤ l1 p + l1 q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      have h1 := ih q
      have h2 := abs_add_le a b
      simp only [add, l1_cons]
      omega

/-- Integer scaling multiplies the coefficient norm by the absolute value of the scalar. -/
lemma l1_scale (c : ℤ) (q : List ℤ) : l1 (scale c q) = |c| * l1 q := by
  unfold scale
  induction q with
  | nil => simp
  | cons b q ih =>
    simp only [List.map_cons, l1_cons, ih, abs_mul]
    ring

/-- The norm of padded convolution is at most the product of the coefficient norms. -/
lemma l1_multiplyPadded_le (p q : List ℤ) : l1 (multiplyPadded p q) ≤ l1 p * l1 q := by
  induction p with
  | nil => simp [multiplyPadded]
  | cons a p ih =>
    have hstep : l1 (add (scale a q) (0 :: multiplyPadded p q))
        ≤ |a| * l1 q + l1 (multiplyPadded p q) := by
      have := l1_add_le (scale a q) (0 :: multiplyPadded p q)
      rw [l1_scale] at this
      simpa using this
    simp only [multiplyPadded, l1_cons]
    rw [add_mul]
    exact hstep.trans (add_le_add le_rfl ih)

/-- Padded convolution has length at most the sum of the input lengths, including empty inputs. -/
lemma length_multiplyPadded_le (p q : List ℤ) : (multiplyPadded p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [multiplyPadded]
  | cons a p ih =>
    simp only [multiplyPadded, length_add, List.length_map, List.length_cons]
    omega

/-- At base `b ≥ 1`, the absolute value of the encoding is at most the
coefficient norm times `b ^ p.length`. -/
lemma abs_encoded_le (b : ℤ) (hb : 1 ≤ b) :
    ∀ p : List ℤ, |encoded b p| ≤ l1 p * b ^ p.length := by
  intro p
  induction p with
  | nil => simp
  | cons a p ih =>
    have hb0 : (0 : ℤ) < b := by omega
    have hpowSucc : (1 : ℤ) ≤ b ^ (p.length + 1) := one_le_pow₀ hb
    calc |encoded b (a :: p)| = |a + b * encoded b p| := rfl
      _ ≤ |a| + |b * encoded b p| := abs_add_le _ _
      _ = |a| + b * |encoded b p| := by rw [abs_mul, abs_of_pos hb0]
      _ ≤ |a| + b * (l1 p * b ^ p.length) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hb0.le)
      _ ≤ (|a| + l1 p) * b ^ (p.length + 1) := by
        have ha : |a| ≤ |a| * b ^ (p.length + 1) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hpowSucc (abs_nonneg a)
        have hp : b * (l1 p * b ^ p.length) = l1 p * b ^ (p.length + 1) := by
          rw [pow_succ]
          ring
        rw [hp, add_mul]
        exact add_le_add ha le_rfl
      _ = l1 (a :: p) * b ^ (a :: p).length := by simp [l1_cons]

/-- Horner evaluation in any ring ignores trailing zero coefficients. -/
lemma horner_append_zeros {R : Type*} [Ring R] (p : List ℤ) (j : ℕ) (x : R) :
    horner x (p ++ List.replicate j 0) = horner x p := by
  induction p with
  | nil =>
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [List.nil_append, horner_nil] at ih ⊢
      simp [List.replicate_succ, ih]
  | cons a p ih => simp only [List.cons_append, horner_cons, ih]

end Polynomial.Int
