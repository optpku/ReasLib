module

public import ReasLib.Algebra.Polynomial.RatCoefficients
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Polynomial.Int

open scoped BigOperators

/-- Cast each ascending integer coefficient to a rational, preserving list length. -/
def toRational (p : List ℤ) : Polynomial.Rat.Coefficients := p.map (fun a : ℤ ↦ (a : ℚ))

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

end Polynomial.Int
