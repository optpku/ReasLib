module

public import ReasLib.Algebra.Polynomial.RatCoefficients
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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
        simp only [List.getD_cons_zero, Nat.sub_zero, zero_le, if_true,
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

end Polynomial.Int
